module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.Tactic

open Filter MeasureTheory ProbabilityTheory Finset
open scoped Topology ENNReal ProbabilityTheory

public section

namespace LandscapeShift

/-- Excess quadratic cost paid by splitting at a point off the straight chord. -/
theorem split_cost (x y z a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (z-x)^2/a + (y-z)^2/b - (y-x)^2/(a+b) =
    (z - (b*x+a*y)/(a+b))^2 * (a+b)/(a*b) := by
  have hab : a+b ≠ 0 := by positivity
  field_simp
  ring

/-- Local error need only be bounded for a fixed positive detour radius. -/
theorem barrier_loss (x y z a b r E L L₁ L₂ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (hz : r ≤ |z - (b*x+a*y)/(a+b)|)
    (hL : -(y-x)^2/(a+b)-E ≤ L)
    (h₁ : L₁ ≤ -(z-x)^2/a+E)
    (h₂ : L₂ ≤ -(y-z)^2/b+E) :
    L₁ + L₂ ≤ L + 3*E - 4*r^2/(a+b) := by
  have hsq : r^2 ≤ (z - (b*x+a*y)/(a+b))^2 := by
    rw [← sq_abs (z - (b*x+a*y)/(a+b))]
    exact pow_le_pow_left₀ hr.le hz 2
  have hw : 4/(a+b) ≤ (a+b)/(a*b) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [sq_nonneg (a-b)]
  have hp := mul_le_mul hsq hw (by positivity) (by positivity)
  rw [← mul_div_assoc, ← mul_div_assoc, ← split_cost x y z a b ha hb] at hp
  rw [mul_comm (r^2) 4] at hp
  simp only [neg_div] at hL h₁ h₂
  linarith

/-- Optimization does not require a shifted maximizer. Good paths have
near-constant potential and a genuine unshifted maximizer is available. -/
theorem variational_sandwich {P : Type*} (len weight : P → ℝ) (good : P → Prop)
    (L W ε M : ℝ) (hε : 0 ≤ ε) (hW : -M ≤ W)
    (hupper : ∀ p, len p ≤ L) (hmax : ∃ p, len p = L)
    (hbad : ∀ p, ¬ good p → len p < L-2*M)
    (hcap : ∀ p, weight p ≤ M)
    (hgood : ∀ p, good p → |weight p-W| ≤ ε)
    (hM : 0 ≤ M) :
    |sSup (Set.range fun p => len p + weight p) - L - W| ≤ ε := by
  have hup : ∀ p, len p + weight p ≤ L + W + ε := by
    intro p
    by_cases hp : good p
    · have := (abs_le.mp (hgood p hp)).2
      linarith [hupper p]
    · linarith [hbad p hp, hcap p]
  have hbdd : BddAbove (Set.range fun p => len p + weight p) := by
    refine ⟨L+W+ε, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact hup p
  obtain ⟨p, hp⟩ := hmax
  have hpg : good p := by
    by_contra hn
    linarith [hbad p hn]
  have hlo := (abs_le.mp (hgood p hpg)).1
  have hle := le_csSup hbdd (Set.mem_range_self p)
  have hge : sSup (Set.range fun p => len p + weight p) ≤ L+W+ε := by
    apply csSup_le ⟨_, Set.mem_range_self p⟩
    rintro _ ⟨p, rfl⟩
    exact hup p
  rw [abs_le]
  constructor <;> linarith

section Sampling

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Integer-shifted covariance rows have a common summable envelope. -/
theorem row_sum_bound {m : ℕ} (g : ℤ → ℝ) (hg : Summable g)
    (hn : ∀ r, 0 ≤ g r) (j : Fin m) :
    (∑ l : Fin m, g ((l.val : ℤ) - j.val)) ≤ ∑' r : ℤ, g r := by
  let f : Fin m → ℤ := fun l => (l.val : ℤ) - j.val
  have hf : Function.Injective f := by
    intro a b hab
    apply Fin.ext
    dsimp [f] at hab
    omega
  change (∑ l : Fin m, g (f l)) ≤ _
  rw [← Finset.sum_image hf.injOn]
  exact hg.sum_le_tsum _ (fun r _ => hn r)

/-- Variance of the unnormalized telescope over slabs and spatial samples.
No independence is required between the spatial samples in a slab. -/
theorem slab_variance [IsFiniteMeasure μ] {n m : ℕ}
    (X : Fin n → Fin m → Ω → ℝ) (g : ℤ → ℝ) (hg : Summable g)
    (hn : ∀ r, 0 ≤ g r) (v : ℝ) (hv : 0 ≤ v)
    (hX : ∀ i j, MemLp (X i j) 2 μ)
    (hc : ∀ i j l, cov[X i j, X i l; μ] ≤ v * g ((l.val : ℤ) - j.val))
    (hI : ∀ i l, i ≠ l →
       (fun ω => ∑ j, X i j ω) ⟂ᵢ[μ] (fun ω => ∑ j, X l j ω)) :
    Var[fun ω => ∑ i, ∑ j, X i j ω; μ] ≤ n * (m * (v * (∑' r, g r))) := by
  let Y : Fin n → Ω → ℝ := fun i ω => ∑ j, X i j ω
  have hY (i) : MemLp (Y i) 2 μ := by
    have he : Y i = ∑ j, X i j := by ext ω; simp [Y, Finset.sum_apply]
    rw [he]
    exact memLp_finsetSum' _ (fun j _ => hX i j)
  have hvs := IndepFun.variance_sum (s := (Finset.univ : Finset (Fin n)))
    (fun i _ => hY i) (by intro i hi l hl hne; exact hI i l hne)
  have hvar : Var[fun ω => ∑ i, ∑ j, X i j ω; μ] = ∑ i, Var[Y i; μ] := by
    have he : (fun ω => ∑ i, ∑ j, X i j ω) = ∑ i, Y i := by
      ext ω; simp [Y, Finset.sum_apply]
    rw [he]
    exact hvs
  rw [hvar]
  calc
    (∑ i : Fin n, Var[Y i; μ]) ≤ ∑ _i : Fin n, (m * (v * (∑' r, g r))) := by
      apply Finset.sum_le_sum
      intro i _
      dsimp [Y]
      rw [variance_fun_sum (hX i)]
      calc
        (∑ j : Fin m, ∑ l : Fin m, cov[X i j, X i l; μ])
            ≤ ∑ _j : Fin m, (v * (∑' r, g r)) := by
          apply Finset.sum_le_sum
          intro j _
          calc
            (∑ l : Fin m, cov[X i j, X i l; μ]) ≤
                ∑ l : Fin m, v * g ((l.val : ℤ) - j.val) :=
              Finset.sum_le_sum (fun l _ => hc i j l)
            _ ≤ _ := by
              rw [← Finset.mul_sum]
              exact mul_le_mul_of_nonneg_left (row_sum_bound g hg hn j) hv
        _ = _ := by simp
    _ = _ := by simp

/-- Geometric variance decay gives almost sure convergence; no cross-mesh
independence is assumed. -/
theorem ae_noise_zero [IsFiniteMeasure μ] (X : ℕ → Ω → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hX : ∀ k, MemLp (X k) 2 μ) (hmean : ∀ k, μ[X k] = 0)
    (hvar : ∀ k, Var[X k; μ] ≤ C * (1/2 : ℝ)^k) :
    ∀ᵐ ω ∂μ, Tendsto (fun k => X k ω) atTop (𝓝 0) := by
  have he (ε : ℝ) (hε : 0 < ε) :
      ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, |X k ω| < ε := by
    let b : ℕ → ℝ := fun k => (C / ε^2) * (1/2 : ℝ)^k
    have hb (k : ℕ) : 0 ≤ b k := by dsimp [b]; positivity
    have hs : Summable b := (summable_geometric_of_lt_one
      (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)).mul_left _
    have hh (k : ℕ) : μ {ω | ε ≤ |X k ω|} ≤ ENNReal.ofReal (b k) := by
      have hk := meas_ge_le_variance_div_sq (hX k) hε
      rw [hmean k] at hk
      simp only [sub_zero] at hk
      refine hk.trans (ENNReal.ofReal_le_ofReal ?_)
      dsimp [b]
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (hvar k) (by positivity)
    have hfin : (∑' k, μ {ω | ε ≤ |X k ω|}) ≠ ∞ := by
      exact ne_top_of_le_ne_top (by rw [← ENNReal.ofReal_tsum_of_nonneg hb hs]; simp)
        (tsum_le_tsum hh)
    filter_upwards [ae_eventually_notMem hfin] with ω hω
    exact hω.mono (fun k hk => lt_of_not_ge hk)
  filter_upwards [ae_all_iff.2 (fun k : ℕ => he (1/(k+1 : ℝ)) (by positivity))] with ω hω
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨k, hk⟩ := exists_nat_gt (1/ε)
  have hk' : 1/(k+1 : ℝ) < ε := by
    apply (div_lt_iff₀ (by positivity)).2
    have hh := (div_lt_iff₀ hε).1 hk
    nlinarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hω k)
  exact ⟨N, fun n hn => by simpa [Real.dist_eq] using (hN n hn).trans hk'⟩

/-- Distinct almost sure responses of the same measurable statistic yield
singularity of the original laws, not just their finite-dimensional marginals. -/
theorem separate_laws {F : Type*} [MeasurableSpace F] (A B : Ω → F)
    (hA : Measurable A) (hB : Measurable B) (stat : ℕ → F → ℝ)
    (hstat : ∀ k, Measurable (stat k)) (a b : ℝ) (hne : a ≠ b)
    (ha : ∀ᵐ ω ∂μ, Tendsto (fun k => stat k (A ω)) atTop (𝓝 a))
    (hb : ∀ᵐ ω ∂μ, Tendsto (fun k => stat k (B ω)) atTop (𝓝 b)) :
    μ.map A ⟂ₘ μ.map B := by
  let E : Set F := {f | Tendsto (fun k => stat k f) atTop (𝓝 b)}
  have hE : MeasurableSet E := measurableSet_tendsto_fun hstat measurable_const
  refine ⟨E, hE, ?_, ?_⟩
  · rw [Measure.map_apply hA hE]
    change μ {ω | Tendsto (fun k => stat k (A ω)) atTop (𝓝 b)} = 0
    have hnot : ∀ᵐ ω ∂μ, ¬ Tendsto (fun k => stat k (A ω)) atTop (𝓝 b) :=
      ha.mono (fun ω hω he => hne (tendsto_nhds_unique hω he))
    simpa only [not_not] using ae_iff.mp hnot
  · rw [Measure.map_apply hB hE.compl]
    change μ {ω | ¬ Tendsto (fun k => stat k (B ω)) atTop (𝓝 b)} = 0
    exact ae_iff.mp hb

/-- The exponents of the two-dimensional averaging grid. -/
theorem normalize_grid (q C K : ℝ) (hq : 0 < q) :
    (1/q^3)^2 * (q^6 * (q^3 * ((C/q^4)*K))) = (C*K)/q := by
  field_simp

/-- From the proved noise estimate and deterministic response, derive the
law-level conclusion for two candidate shifts of a common base field. -/
theorem sampling_singularity [IsFiniteMeasure μ]
    {F : Type*} [MeasurableSpace F] (base A B : Ω → F)
    (hA : Measurable A) (hB : Measurable B)
    (stat : ℕ → F → ℝ) (hstat : ∀ k, Measurable (stat k))
    (C a b : ℝ) (hC : 0 ≤ C) (hne : a ≠ b)
    (hX : ∀ k, MemLp (fun ω => stat k (base ω)) 2 μ)
    (hm : ∀ k, ∫ ω, stat k (base ω) ∂μ = 0)
    (hv : ∀ k, Var[fun ω => stat k (base ω); μ] ≤ C * (1/2 : ℝ)^k)
    (ha : ∀ᵐ ω ∂μ, Tendsto (fun k => stat k (A ω) - stat k (base ω)) atTop (𝓝 a))
    (hb : ∀ᵐ ω ∂μ, Tendsto (fun k => stat k (B ω) - stat k (base ω)) atTop (𝓝 b)) :
    μ.map A ⟂ₘ μ.map B := by
  have hz := ae_noise_zero (fun k ω => stat k (base ω)) C hC hX hm hv
  apply separate_laws A B hA hB stat hstat a b hne
  · filter_upwards [ha, hz] with ω h₁ h₂
    simpa only [sub_add_cancel, add_zero] using h₁.add h₂
  · filter_upwards [hb, hz] with ω h₁ h₂
    simpa only [sub_add_cancel, add_zero] using h₁.add h₂

def gridSize (k p : ℕ) : ℕ := (2^k)^p

noncomputable def gridStatistic {F : Type*}
    (V : (k : ℕ) → F → Fin (gridSize k 6) → Fin (gridSize k 3) → ℝ)
    (k : ℕ) (f : F) : ℝ :=
  (1/(gridSize k 3 : ℝ)) * ∑ i, ∑ j, V k f i j

/-- End-to-end sampling theorem from spatial covariance, temporal independence
and the deterministic shift responses. The observable V contains the centered,
parabolically corrected passage values. -/
theorem grid_singularity [IsFiniteMeasure μ]
    {F : Type*} [MeasurableSpace F] (base A B : Ω → F)
    (hA : Measurable A) (hB : Measurable B)
    (V : (k : ℕ) → F → Fin (gridSize k 6) → Fin (gridSize k 3) → ℝ)
    (hVmeas : ∀ k i j, Measurable (fun f => V k f i j))
    (g : ℤ → ℝ) (hg : Summable g) (hgn : ∀ r, 0 ≤ g r)
    (C a b : ℝ) (hC : 0 ≤ C) (hne : a ≠ b)
    (hV : ∀ k i j, MemLp (fun ω => V k (base ω) i j) 2 μ)
    (hmean : ∀ k, ∫ ω, ∑ i, ∑ j, V k (base ω) i j ∂μ = 0)
    (hc : ∀ k i j l, cov[fun ω => V k (base ω) i j, fun ω => V k (base ω) i l; μ]
         ≤ (C / ((2 : ℝ)^k)^4) * g ((l.val : ℤ)-j.val))
    (hI : ∀ k i l, i ≠ l →
       (fun ω => ∑ j, V k (base ω) i j) ⟂ᵢ[μ] (fun ω => ∑ j, V k (base ω) l j))
    (ha : ∀ᵐ ω ∂μ, Tendsto (fun k => gridStatistic V k (A ω) -
       gridStatistic V k (base ω)) atTop (𝓝 a))
    (hb : ∀ᵐ ω ∂μ, Tendsto (fun k => gridStatistic V k (B ω) -
       gridStatistic V k (base ω)) atTop (𝓝 b)) :
    μ.map A ⟂ₘ μ.map B := by
  have hstat (k : ℕ) : Measurable (gridStatistic V k) := by
    have hs : Measurable (fun f => ∑ i, ∑ j, V k f i j) :=
      Finset.measurable_fun_sum (Finset.univ : Finset (Fin (gridSize k 6)))
        (fun i _ => Finset.measurable_fun_sum (Finset.univ : Finset (Fin (gridSize k 3)))
          (fun j _ => hVmeas k i j))
    exact measurable_const.mul hs
  have hK : 0 ≤ ∑' r, g r := tsum_nonneg hgn
  refine sampling_singularity base A B hA hB _ hstat (C * ∑' r, g r) a b
      (mul_nonneg hC hK) hne ?_ ?_ ?_ ha hb
  · intro k
    have hr (i : Fin (gridSize k 6)) :
        MemLp (fun ω => ∑ j, V k (base ω) i j) 2 μ := by
      have he : (fun ω => ∑ j, V k (base ω) i j) =
          ∑ j, (fun ω => V k (base ω) i j) := by ext ω; simp [Finset.sum_apply]
      rw [he]
      exact memLp_finsetSum' _ (fun j _ => hV k i j)
    have he : (fun ω => ∑ i, ∑ j, V k (base ω) i j) =
        ∑ i, (fun ω => ∑ j, V k (base ω) i j) := by ext ω; simp [Finset.sum_apply]
    have hmem : MemLp (fun ω => ∑ i, ∑ j, V k (base ω) i j) 2 μ := by
      rw [he]
      exact memLp_finsetSum' _ (fun i _ => hr i)
    exact hmem.const_mul _
  · intro k
    dsimp [gridStatistic]
    rw [integral_const_mul, hmean, mul_zero]
  · intro k
    dsimp [gridStatistic]
    rw [variance_const_mul]
    have hv := slab_variance (μ := μ) (fun i j ω => V k (base ω) i j)
      g hg hgn (C / ((2 : ℝ)^k)^4) (by positivity) (hV k) (hc k) (hI k)
    refine (mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans_eq ?_
    simp only [gridSize, Nat.cast_pow, Nat.cast_ofNat]
    rw [normalize_grid _ C _ (by positivity), div_eq_mul_inv, ← inv_pow]
    norm_num

end Sampling

#print axioms grid_singularity
#print axioms normalize_grid
#print axioms sampling_singularity
#print axioms row_sum_bound
#print axioms slab_variance
#print axioms ae_noise_zero
#print axioms separate_laws
#print axioms split_cost
#print axioms barrier_loss
#print axioms variational_sandwich

end LandscapeShift

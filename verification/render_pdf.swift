import Foundation
import PDFKit
import AppKit
let args = CommandLine.arguments
guard let pdf = PDFDocument(url: URL(fileURLWithPath: args[1])) else { exit(1) }
let w = 600, h = 780
guard let bitmap = NSBitmapImageRep(bitmapDataPlanes: nil, pixelsWide: 2*w,
   pixelsHigh: ((pdf.pageCount+1)/2)*h, bitsPerSample: 8, samplesPerPixel: 4,
   hasAlpha: true, isPlanar: false, colorSpaceName: .deviceRGB, bytesPerRow: 0, bitsPerPixel: 0),
   let ctx = NSGraphicsContext(bitmapImageRep: bitmap) else { exit(2) }
NSGraphicsContext.saveGraphicsState()
NSGraphicsContext.current = ctx
NSColor(white: 0.8, alpha: 1).setFill()
NSBezierPath(rect: CGRect(x:0, y:0, width:bitmap.pixelsWide, height:bitmap.pixelsHigh)).fill()
for i in 0..<pdf.pageCount {
   guard let p = pdf.page(at:i), let extracted = p.string,
       extracted.count > 100 else { exit(3) }
   let y = ((pdf.pageCount+1)/2 - 1 - i/2)*h
   let im = p.thumbnail(of: CGSize(width:w-12, height:h-12), for:.mediaBox)
   im.draw(in: NSRect(x: i%2*w+6, y:y+6, width:w-12, height:h-12))
   print("Page \(i+1): reopened, rendered, \(extracted.count) extracted characters")
}
NSGraphicsContext.restoreGraphicsState()
try bitmap.representation(using:.png,properties:[:])!.write(to:URL(fileURLWithPath:args[2]))

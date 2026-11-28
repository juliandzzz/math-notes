import fs from "node:fs";
import { createRequire } from "node:module";
import path from "node:path";
import { fileURLToPath } from "node:url";

const FRONTEND_DIR = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const FONT_OUT_DIR = path.join(FRONTEND_DIR, "public", "static", "mathjax-fonts");

function syncFonts() {
  const realMjxPkg = fs.realpathSync(
    path.join(FRONTEND_DIR, "node_modules", "mathjax", "package.json"),
  );
  const req = createRequire(realMjxPkg);
  const fontPkg = req.resolve("@mathjax/mathjax-newcm-font/package.json");
  const srcDir = path.join(path.dirname(fontPkg), "chtml", "woff2");
  fs.mkdirSync(FONT_OUT_DIR, { recursive: true });

  const srcFiles = new Set(fs.readdirSync(srcDir).filter((name) => name.endsWith(".woff2")));
  for (const existing of fs.readdirSync(FONT_OUT_DIR)) {
    if (!srcFiles.has(existing)) {
      fs.unlinkSync(path.join(FONT_OUT_DIR, existing));
    }
  }

  let copied = 0;
  for (const name of srcFiles) {
    const src = path.join(srcDir, name);
    const dst = path.join(FONT_OUT_DIR, name);
    const srcStat = fs.statSync(src);
    if (fs.existsSync(dst)) {
      const dstStat = fs.statSync(dst);
      if (dstStat.size === srcStat.size && dstStat.mtimeMs >= srcStat.mtimeMs) continue;
    }
    fs.copyFileSync(src, dst);
    copied++;
  }
  return { total: srcFiles.size, copied };
}

const fonts = syncFonts();
process.stdout.write(`${JSON.stringify({ fonts })}\n`);

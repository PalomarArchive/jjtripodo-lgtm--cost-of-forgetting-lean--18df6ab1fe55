# Comparator verification history

The independent check of commit `9a810783d4a4fc174247c7d4e8a22d1b2e1dca7d` on 20 December 2026 passed the stock sandboxed Comparator with the Lean default kernel (exit 0, log SHA-256 prefix `6f3f56e2429c28ce`). A previous local provided-exports attempt stopped during sandbox setup. The successful run used a real dependency cache in a sandbox-capable environment.

The follow-up adds submission metadata and the module header in the standalone axiom-printing target. Challenge, Solution, the proof modules and comparator.json are unchanged. The parent result describes that precise snapshot. Run `lake comparator --config comparator.json` on the selected revision for a fresh verdict.

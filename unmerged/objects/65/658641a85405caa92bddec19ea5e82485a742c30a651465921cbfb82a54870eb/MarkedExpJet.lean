import Q484.MixedFull.JetConvolution

namespace Q484.Mixed
open scoped Classical
noncomputable def markedExpJet {F : Type} [Field F] {d : ℕ} (t : Fin d) (a : F)
    (k : Fin d → ℕ) : F :=
  if ∀ i, i ≠ t → k i = 0 then a ^ k t / ((k t).factorial : F) else 0
end Q484.Mixed

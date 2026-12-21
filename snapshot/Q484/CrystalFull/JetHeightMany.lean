import Q484.CrystalFull.JetHeightExtensionFamily

namespace Q484.CrystalFull
open MvPolynomial Q484.Smooth
variable {ι σ F K : Type*} [Field F] [Field K]
abbrev JetManyCoordinates (ι σ : Type*) := (ι × Fin 3) ⊕ Option σ

def jetManySlot (s : σ) : HorizontalCoordinates ι → JetManyCoordinates ι σ
  | .inl a => .inl a
  | .inr false => .inr none
  | .inr true => .inr (some s)

noncomputable def jetManyVars (w : σ → F) : JetManyCoordinates ι σ → MvPolynomial (ι × Fin 3) F
  | .inl a => X a
  | .inr none => 0
  | .inr (some s) => C (w s)

variable [CharZero F] [CharZero K] [Fintype ι] [Fintype σ]

noncomputable def jetManyField (c : ι → σ) (A B : σ → Polynomial F) :
    Derivation F (MvPolynomial (JetManyCoordinates ι σ) F)
      (MvPolynomial (JetManyCoordinates ι σ) F) :=
  polynomialField fun
    | .inl a => rename (jetManySlot (c a.1))
        (jetStandardField ι (A (c a.1)) (B (c a.1)) (X (.inl a)))
    | .inr none => 1
    | .inr (some s) => rename (jetManySlot s)
        (jetStandardField ι (A s) (B s) (X (.inr true)))

theorem jetManyField_map_X (j : F →+* K) (c : ι → σ) (A B : σ → Polynomial F)
    (i : JetManyCoordinates ι σ) :
    MvPolynomial.map j (jetManyField c A B (X i)) =
      jetManyField c (fun s => (A s).map j) (fun s => (B s).map j) (X i) := by
  rw [jetManyField,jetManyField,polynomialField_X,polynomialField_X]
  rcases i with a | (_ | s) <;> simp only [jetFieldRename_map,jetStandardField_map_X,map_one]

noncomputable def jetManyTransport (c : ι → σ) (A B : σ → Polynomial F)
    (f : MvPolynomial (ι × Fin 3) F) (u : F) (H : ℕ) : MvPolynomial (ι × Fin 3) F :=
  aeval (jetManyVars (fun s => ((A s^3-27*B s^2).eval 0)⁻¹))
    (transportPolynomial (jetManyField c A B) (rename Sum.inl f) u H)

end Q484.CrystalFull

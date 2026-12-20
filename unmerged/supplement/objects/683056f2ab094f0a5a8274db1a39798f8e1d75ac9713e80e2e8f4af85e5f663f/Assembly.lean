import Q484.Signed.CMSignedFamily
import Q484.Signed.CMTriple

namespace Q484.Signed
open Q484.Crystal

variable {L : Type*} [Field L]
local notation "Mâ‚‚" => Matrix (Fin 2) (Fin 2) L

/-- Lines 3876â€“3935. The signed quantities are considered over the matrix field
for an arbitrary family of finite blocks. -/
theorem cm_signed_and_triples_of_frobenius {I F : Type*} {Î¹ : I â†’ Type*}
    [Field F] [Algebra F L] [âˆ€ i, Fintype (Î¹ i)] [âˆ€ i, DecidableEq (Î¹ i)]
    [âˆ€ i, Nonempty (Î¹ i)]
    (J P Q T : Mâ‚‚) {a b : L} (hab : a â‰  b)
    (act : J * !![a,0;0,b] = !![a,0;0,b] * J âˆ¨ J * !![a,0;0,b] = !![b,0;0,a] * J)
    (htr : J.trace âˆˆ (âŠ¥ : IntermediateField F L))
    (hd : J.det âˆˆ (âŠ¥ : IntermediateField F L)) (hne : J.det â‰  0)
    (hp : P âˆˆ cmMatrices (âŠ¥ : IntermediateField F L).toSubfield)
    (hq : Q âˆˆ cmMatrices (âŠ¥ : IntermediateField F L).toSubfield)
    (ht : T = Q * J * P)
    (q : âˆ€ i, Î¹ i â†’ L) (H : âˆ€ i, Sym2 (Î¹ i) â†’ L)
    (marks : âˆ€ s : Finset I, AlgebraicIndependent F
      (fun z : Î£ i : â†¥s, Î¹ i.val âŠ• Sym2 (Î¹ i.val) =>
        Sum.elim (q z.1.val) (H z.1.val) z.2))
    (l m A B u v w z : I â†’ matrixField F T)
    (hl : âˆ€ i, l i â‰  0) (hm : âˆ€ i, m i â‰  0)
    (hu : âˆ€ i, u i â‰  0) (hw : âˆ€ i, w i â‰  0) (hB : âˆ€ i, B i â‰  0)
    (hdet : âˆ€ i, u i * z i - v i * w i â‰  0) :
    let y := fun j : I Ã— Bool =>
      let i := j.1
      let c := if j.2 then signedSlope (A i) (B i) (w i) (z i)
        else signedSlope (A i) (B i) (u i) (v i)
      ((l i : L) â€¢ ((Matrix.of fun a b => H i s(a,b)) +
        (c : L) â€¢ Matrix.vecMulVec (q i) (q i))).det / (m i : L) ^ 2
    (âˆƒ r : Option (I Ã— Bool), AlgebraicIndependent (matrixField F T)
      (fun j : {j : I Ã— Bool // some j â‰  r} => y j.val)) âˆ§
    Set.Subsingleton {j | y j = 0} ∧
    (∀ i, matrixField F (Y i) = matrixField F T) ∧
    let E := algebraicClosure (matrixField F T) L
    ∀ {i j : I} {W : Submodule E (ι i → E)} {U : Submodule E (ι j → E)}
      [Nonempty (Fin (Module.finrank E W))] [Nonempty (Fin (Module.finrank E U))]
      {c d : E},
      cmFormValue (cmColumns (Module.finBasis E W)) c (q i) (H i) = 0 →
      cmFormValue (cmColumns (Module.finBasis E U)) d (q j) (H j) = 0 →
      (⟨i,W,c⟩ : Σ k, Submodule E (ι k → E) × E) = ⟨j,U,d⟩ := by
  intro y
  obtain ⟨hi,hz⟩ := cm_signed_of_frobenius (F := F) J P Q T hab act htr hd hne hp hq ht
    q H marks l m A B u v w z hl hm hu hw hB hdet
  refine ⟨hi,hz,?_,?_⟩
  · intro i
    obtain ⟨A₀,B₀,h⟩ := pull i
    exact (cmCommon A₀ B₀ T (Y i) h).symm
  · intro E i j W U _ _ c d hW hU
    have hk := cm_frobenius_trdeg F J P Q T hab act htr hd hne hp hq ht
    have hx := cm_finite_blocks (fun z : Σ i, ι i ⊕ Sym2 (ι i) =>
        Sum.elim (q z.1) (H z.1) z.2) marks
    exact cm_triple_unique q H hx (cm_closure_trdeg (matrixField F T) hk) hW hU

end Q484.Signed

#print axioms Q484.Signed.cm_signed_and_triples_of_frobenius

import Q484.Crystal.ExceptionNeroPeterMerge

namespace Q484.Crystal
open scoped Matrix
variable {K I : Type} [Field K]

def neroRightTranslate (M : I → NeroSL K) (F : (I → NeroSL K) → K) :
    (I → NeroSL K) → K := fun x =>
  F (fun i => ⟨(x i).val * (M i).val, by
    rw [Matrix.det_mul, (x i).property, (M i).property, one_mul]⟩)

def neroMultiplierSpace (S D : Submodule K ((I → NeroSL K) → K)) :
    Submodule K ((I → NeroSL K) → K) where
  carrier := {F | ∀ G ∈ D, F * G ∈ S}
  zero_mem' := by intro G _; rw [zero_mul]; exact S.zero_mem
  add_mem' := by
    intro F H hF hH G hG
    rw [add_mul]
    exact S.add_mem (hF G hG) (hH G hG)
  smul_mem' := by
    intro c F hF G hG
    rw [smul_mul_assoc]
    exact S.smul_mem c (hF G hG)

theorem exceptionNeroMultiplierStable (S D : Submodule K ((I → NeroSL K) → K))
    (hs : ∀ M F, F ∈ S → neroRightTranslate M F ∈ S)
    (hd : ∀ M G, G ∈ D → neroRightTranslate M G ∈ D)
    (M : I → NeroSL K) (F : (I → NeroSL K) → K) (hF : F ∈ neroMultiplierSpace S D) :
    neroRightTranslate M F ∈ neroMultiplierSpace S D := by
  let N : I → NeroSL K := fun i => ⟨(M i).val⁻¹, by
    rw [Matrix.det_nonsing_inv, (M i).property, Ring.inverse_one]⟩
  intro G hG
  have back (x : I → NeroSL K) :
      neroRightTranslate M (neroRightTranslate N G) x = G x := by
    unfold neroRightTranslate
    apply congrArg G
    funext i
    apply Subtype.ext
    change (x i).val * (M i).val * (M i).val⁻¹ = (x i).val
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (by rw [(M i).property]; exact isUnit_one),
      Matrix.mul_one]
  have e : neroRightTranslate M F * G =
      neroRightTranslate M (F * neroRightTranslate N G) := by
    funext x
    change neroRightTranslate M F x * G x =
      neroRightTranslate M F x * neroRightTranslate M (neroRightTranslate N G) x
    rw [back]
  rw [e]
  exact hs M _ (hF _ (hd N G hG))

open Classical in
theorem exceptionNeroMultiplierMerge [Fintype I] {J : Type} [Fintype J]
    (S D : Submodule K ((I → NeroSL K) → K))
    (hs : ∀ M F, F ∈ S → neroRightTranslate M F ∈ S)
    (hd : ∀ M G, G ∈ D → neroRightTranslate M G ∈ D)
    (F : (I → NeroSL K) → K) (hF : ∀ G ∈ D, F * G ∈ S)
    (n : I → ℕ) (nodes : ∀ i, Fin (n i+1) ↪ K)
    (hb : ∀ i (d : ℕ), d ≤ n i → ∀ j : Fin (d+1), (d.choose j.val : K) ≠ 0)
    (label : J → (∀ i, NeroPeterIndex (n i))) (v : J → (I → NeroSL K) → K)
    (h : ∀ M, neroRightTranslate M F = ∑ j, (∏ i, fourPeterEntry (M i).val
      (label j i).1.val (label j i).2.1.val (label j i).2.2.val) • v j) :
    ∀ a, ∀ G ∈ D, (∑ j ∈ Finset.univ.filter (fun j => label j = a), v j) * G ∈ S := by
  have incl : Submodule.span K (Set.range (fun M => neroRightTranslate M F)) ≤
      neroMultiplierSpace S D := by
    apply Submodule.span_le.mpr
    rintro _ ⟨M, rfl⟩
    exact exceptionNeroMultiplierStable S D hs hd M F hF
  intro a
  exact incl (exceptionNeroPeterMerge n nodes hb label (fun M => neroRightTranslate M F) v h a)

#print axioms exceptionNeroMultiplierStable
#print axioms exceptionNeroMultiplierMerge
end Q484.Crystal

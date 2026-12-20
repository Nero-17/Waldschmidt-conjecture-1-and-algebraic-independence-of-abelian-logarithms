import Q484.HeightFull.AbscissaLift
namespace Q484.HeightFull
open WeierstrassCurve.Affine Q484.Height.MarkedProjection
open scoped Classical

theorem abscissaLiftRows {F Ω I : Type} [Field F] [Field Ω] [DecidableEq F] [DecidableEq Ω]
    {K : I → Type} (f : F →+* Ω) (E : WeierstrassCurve.Affine Ω)
    (g₂ g₃ : I → F)
    (model : ∀ i, markedShort (f (g₂ i)) (f (g₃ i)) = E)
    (a : Values (F:=F) K) (xp xm : ∀ i, K i → F)
    (Y : I → E.Point) (T : ∀ i, K i → E.Point)
    (ok : Prop)
    (points : ok → ∀ i, ∃ (P : (markedShort (g₂ i) (g₃ i)).Point)
      (D : K i → (markedShort (g₂ i) (g₃ i)).Point),
      let lift := abscissaLift f ((markedShort_map f (g₂ i) (g₃ i)).trans (model i))
      lift P = Y i ∧ (∀ k, lift (D k) = T i k) ∧ a.W i = markedX P ∧
      (∀ k, xp i k = markedX (P + D k)) ∧ (∀ k, xm i k = markedX (P - D k))) :
    (ok → ∀ i, f (a.W i) = markedX (Y i)) ∧
    (ok → ∀ i k, f (xp i k) = markedX (Y i + T i k)) ∧
    (ok → ∀ i k, f (xm i k) = markedX (Y i - T i k)) := by
  have eq i := (markedShort_map f (g₂ i) (g₃ i)).trans (model i)
  refine ⟨?_,?_,?_⟩
  · intro good i
    obtain ⟨P,D,hP,_,hw,_⟩ := points good i
    rw [hw,abscissaLift_X f (eq i),hP]
  · intro good i k
    obtain ⟨P,D,hP,hD,_,hp,_⟩ := points good i
    rw [hp k,abscissaLift_X f (eq i),map_add,hP,hD]
  · intro good i k
    obtain ⟨P,D,hP,hD,_,_,hm⟩ := points good i
    rw [hm k,abscissaLift_X f (eq i),map_sub,hP,hD]

#print axioms abscissaLiftRows
end Q484.HeightFull

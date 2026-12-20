import Q484.SignedFull.RightSliceBounds
namespace Q484.HeightGrid
open Q484.Local Q484.Tensor MvPolynomial
variable {F X V Z W Y P : Type} [Field F] [NumberField F] [Fintype V] [Fintype X] [DecidableEq X]

theorem right_places_joint (S : Finset P) (ops : P → Z → Matrix X X (MvPolynomial V F))
    (words : W → List Z) (out : Matrix Y X F) (input : Matrix X Y F) (c : F)
    {n d : ℕ} (hdeg : ∀ v ∈ S, ∀ z i j, (ops v z i j).totalDegree ≤ d)
    (hlen : ∀ w, (words w).length ≤ n) {H A D E : ℝ}
    (hop : jointEnvelope (fun z => ∃ v ∈ S, ∃ t i j e, (ops v t i j).coeff e = z) H)
    (ho : jointEnvelope (fun z => ∃ i j, out i j = z) A)
    (hi : jointEnvelope (fun z => ∃ i j, input i j = z) D)
    (hc : jointEnvelope (fun z => c = z) E) :
    jointEnvelope (fun z => ∃ v ∈ S, ∃ l k e,
      (C c * sliceMatrix (ops v) words (out.map C) (input.map C) l k).coeff e = z)
      (n * (H + Real.log (max 1 (Fintype.card X : ℝ) * ((d : ℝ)+1)^Fintype.card V))
       + D + Real.log ((Fintype.card X : ℝ)+1) + A + Real.log ((Fintype.card X : ℝ)+1) + E) := by
  let allOps := fun p : ↥S × Z => ops p.1.val p.2
  let allWords := fun p : ↥S × W => (words p.2).map (Prod.mk p.1)
  have h := right_slice_joint (n := n) allOps allWords (fun _ : Unit => out) input c
    (fun p => hdeg p.1.val p.1.property p.2)
    (fun p => by simpa only [allWords,List.length_map] using hlen p.2)
    (hop.mono (by rintro _ ⟨⟨v,t⟩,i,j,e,rfl⟩; exact ⟨v.val,v.property,t,i,j,e,rfl⟩) le_rfl)
    (ho.mono (by rintro _ ⟨_,i,j,rfl⟩; exact ⟨i,j,rfl⟩) le_rfl) hi hc
  refine h.mono ?_ le_rfl
  rintro _ ⟨v,hv,⟨l,i⟩,k,e,rfl⟩
  refine ⟨(),((⟨v,hv⟩,l),i),k,e,?_⟩
  simp only [sliceMatrix, Matrix.of_apply, allWords, List.map_map, Function.comp_def, allOps]
end Q484.HeightGrid


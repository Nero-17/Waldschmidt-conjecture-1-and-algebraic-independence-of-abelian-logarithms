import U30_digits
namespace Q484.Perimeter.Digits1513
open scoped Classical

theorem u30_shifted_layer_free (d : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 ((2*d)^d) ∧
      d^d ≤ (1 + d * (d-1)^2) * S.card ∧ ThreeAPFree (S : Set ℕ) := by
  classical
  obtain ⟨k,_,_,hcard,hinj,hbound⟩ := u30_largest_layer d
  let layer := Finset.univ.filter (fun x : Fin d → Fin d => energy x = k)
  let code := fun x : Fin d → Fin d => encode x + 1
  refine ⟨layer.image code, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_Icc.mpr (hbound x hx)
  · have hsize : (layer.image code).card = layer.card := Finset.card_image_iff.mpr hinj
    rw [hsize]
    exact hcard
  · intro a ha b hb c hc he
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hc
    have e : encode x + encode z = encode y + encode y := by
      change encode x + 1 + (encode z + 1) = encode y + 1 + (encode y + 1) at he
      omega
    exact congrArg code (strictLayer x y z
      ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
      ((Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hy).2.symm) e)
end Q484.Perimeter.Digits1513

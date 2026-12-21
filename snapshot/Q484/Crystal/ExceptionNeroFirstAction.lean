import Q484.Crystal.ExceptionNeroFirstCopy
import Q484.Tensor.Relabel

namespace Q484.Crystal.NeroFirstCopy
noncomputable section
open Classical Q484.Tensor

variable {I J R : Type} [CommRing R] {k d : ℕ}
    (w : J → Fin k → I × Fin 4) (first : Fin k)
    (g : I × Fin 4 → Matrix (Fin 2) (Fin 2) R)
    (e : Coord I J ≃ Fin d)

def block : Coord I J → Coord I J → R
  | .inl _, .inl _ => 1
  | .inr (l, a), .inr (m, b) => if l = m then g (original w first m) a b else 0
  | _, _ => 0

def physical : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun a b => block w first g (e.symm a) (e.symm b)

def localTensor (j : J) : Matrix (Fin k → Fin 2) (Fin k → Fin 2) R :=
  Matrix.of fun a b => ∏ s, g (w j s) (a s) (b s)

theorem block_zero (l : Label I J) (a : Coord I J) (b : Fin 2)
    (h : Sum.inr (l, bit a) ≠ a) :
    block w first g a (.inr (l,b)) = 0 := by
  rcases a with u | ⟨m,c⟩
  · rfl
  · have hm : m ≠ l := by
      intro he
      subst m
      exact h rfl
    simp [block, hm]

theorem act_one (j : J) (x : (Fin k → Fin 2) → R) (a : Fin k → Coord I J) :
    (tensorMatrix k (physical w first g e)).mulVec
      (fun t => insertWord w first j x (e.symm ∘ t)) (e ∘ a) =
    insertWord w first j ((localTensor w g j).mulVec x) a := by
  let f := fun b : Fin k → Fin 2 => e ∘ address w first j b
  have hf : Function.Injective f := by
    intro b c h
    have ha : address w first j b = address w first j c :=
      funext fun s => e.injective (congrFun h s)
    exact (address_inj w first ha).2
  let F := fun t : Fin k → Fin d =>
    tensorMatrix k (physical w first g e) (e ∘ a) t *
      insertWord w first j x (e.symm ∘ t)
  change (∑ t, F t) = _
  have restrict : (∑ t, F t) = ∑ b, F (f b) := by
    rw [← Finset.sum_image hf.injOn]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro t _ ht
    have hn : address w first j (bit ∘ (e.symm ∘ t)) ≠ e.symm ∘ t := by
      intro he
      apply ht
      refine Finset.mem_image.mpr ⟨bit ∘ (e.symm ∘ t), Finset.mem_univ _, ?_⟩
      exact (congrArg (fun z => e ∘ z) he).trans (funext fun s => e.apply_symm_apply (t s))
    have hz : insertWord w first j x (e.symm ∘ t) = 0 := if_neg hn
    unfold F
    rw [hz, mul_zero]
  rw [restrict]
  have term (b : Fin k → Fin 2) :
      F (f b) = (∏ s, block w first g (a s) (address w first j b s)) * x b := by
    have hb : e.symm ∘ f b = address w first j b :=
      funext fun s => e.symm_apply_apply _
    have hx : insertWord w first j x (address w first j b) = x b :=
      congrFun (recover w first j x) b
    unfold F
    rw [hb, hx]
    simp only [tensorMatrix, physical, Matrix.of_apply, f, Function.comp_apply,
      Equiv.symm_apply_apply]
  simp only [term]
  simp only [insertWord, LinearMap.coe_mk, AddHom.coe_mk]
  split
  next h =>
    change _ = ∑ b, localTensor w g j (bit ∘ a) b * x b
    refine Finset.sum_congr rfl fun b _ => ?_
    apply congrArg (· * x b)
    change _ = ∏ s, g (w j s) ((bit ∘ a) s) (b s)
    refine Finset.prod_congr rfl fun s _ => ?_
    have hs := congrFun h s
    conv_lhs => rw [← hs]
    simp [address, block]
  next h =>
    obtain ⟨s, hs⟩ := Function.ne_iff.mp h
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Finset.prod_eq_zero (Finset.mem_univ s)
      (block_zero w first g (copy w first j s) (a s) (b s) hs), zero_mul]

theorem act_rightInput [Fintype J] (x : J → (Fin k → Fin 2) → R) :
    (tensorMatrix k (physical w first g e)).mulVec
      (fun t => rightInput w first x (e.symm ∘ t)) =
    fun t => rightInput w first (fun j => (localTensor w g j).mulVec (x j)) (e.symm ∘ t) := by
  have expand (y : J → (Fin k → Fin 2) → R) :
      (fun t => rightInput w first y (e.symm ∘ t)) =
        ∑ j, fun t => insertWord w first j (y j) (e.symm ∘ t) := by
    funext t
    simp only [rightInput, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      Finset.sum_apply]
  rw [expand, expand]
  change (tensorMatrix k (physical w first g e)).mulVecLin _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  funext t
  have h := act_one w first g e j (x j) (e.symm ∘ t)
  rw [show e ∘ (e.symm ∘ t) = t from funext fun s => e.apply_symm_apply (t s)] at h
  exact h

end
end Q484.Crystal.NeroFirstCopy

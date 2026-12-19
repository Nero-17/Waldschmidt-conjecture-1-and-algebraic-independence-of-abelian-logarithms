import Q484.Crystal.ExceptionNeroCupN7Units

namespace Q484.Crystal.NeroFirstCopy
variable {R C T V D : Type*} [CommRing R] [CommRing C] [CommRing T] [CommRing V]
    [CommRing D] [Algebra R C] [Algebra R T] [Algebra R V] [Algebra R D]

theorem cupN7_refine (i : T →ₗ[R] D) (j : V →ₗ[R] D)
    (f : C →ₗ[R] T) (res : T →ₗ[R] R)
    (cover : ∀ x v, i x = j v → ∃ c, f c = x)
    (split : ∀ z : D, ∃ x v, z = i x - j v)
    (vanish : ∀ c, res (f c) = 0)
    (δ : Derivation R D D) (δT : Derivation R T T) (δV : Derivation R V V)
    (hi : ∀ x, δ (i x) = i (δT x)) (hj : ∀ v, δ (j v) = j (δV v))
    (ex : ∀ x, res (δT x) = 0) :
    ∃ F : D →ₗ[R] R, (∀ x, F (i x) = res x) ∧ (∀ v, F (j v) = 0) ∧
      (∀ z, F (δ z) = 0) ∧ ∀ G : D →ₗ[R] R,
        (∀ x, G (i x) = res x) → (∀ v, G (j v) = 0) → G = F := by
  choose x v h using split
  have ev (z : D) (a : T) (b : V) (e : z = i a - j b) : res (x z) = res a := by
    have eq : i (x z - a) = j (v z - b) := by
      rw [map_sub,map_sub]
      have he := (h z).symm.trans e
      calc
        _ = (i (x z) - j (v z)) + (j (v z) - i a) := by abel
        _ = _ := by rw [he]; abel
    obtain ⟨c,hc⟩ := cover _ _ eq
    apply sub_eq_zero.mp
    rw [← map_sub,← hc,vanish]
  let F : D →ₗ[R] R :=
    { toFun := fun z => res (x z)
      map_add' := by
        intro z w
        rw [ev (z+w) (x z + x w) (v z + v w) (by rw [map_add,map_add,← sub_add_sub_comm]; exact congrArg₂ (· + ·) (h z) (h w)),map_add]
      map_smul' := by
        intro a z
        rw [ev (a • z) (a • x z) (a • v z) (by rw [map_smul,map_smul,← smul_sub,← h]),map_smul]
        rfl }
  have ri (a : T) : F (i a) = res a := ev _ _ 0 (by rw [map_zero,sub_zero])
  have rj (b : V) : F (j b) = 0 :=
    (ev (j b) 0 (-b) (by rw [map_zero,map_neg,zero_sub,neg_neg])).trans (map_zero res)
  refine ⟨F,ri,rj,?_,?_⟩
  · intro z
    rw [h z,map_sub δ,hi,hj,map_sub F,ri,rj,ex,sub_zero]
  · intro G gi gj
    apply LinearMap.ext
    intro z
    rw [h z,map_sub G,map_sub F,gi,gj,ri,rj]

end Q484.Crystal.NeroFirstCopy

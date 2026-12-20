import Mathlib

namespace Q484.Height

variable {I G F W : Type*} [AddCommGroup G] [Field F] [CharZero F]
    [AddCommGroup W] [Module F W]

theorem rankAddExt (P : I → G)
    (e₀ : Module.Basis I ℤ (G ⧸ Submodule.torsion ℤ G))
    (hp : ∀ i, (Submodule.torsion ℤ G).mkQ (P i) = e₀ i)
    (u v : G → F) (hu : ∀ x y, u (x + y) = u x + u y)
    (hv : ∀ x y, v (x + y) = v x + v y)
    (h : ∀ i, u (P i) = v (P i)) : ∀ x, u x = v x := by
  let d : G →+ F := {
    toFun := fun x => u x - v x
    map_zero' := by
      have a := hu 0 0
      have b := hv 0 0
      simp only [add_zero] at a b
      exact sub_eq_zero.mpr ((add_left_cancel (show u 0 + u 0 = u 0 + 0 by rw [add_zero, ← a])).trans
        (add_left_cancel (show v 0 + v 0 = v 0 + 0 by rw [add_zero, ← b])).symm)
    map_add' := by intro x y; rw [hu, hv]; abel }
  have hk : Submodule.torsion ℤ G ≤ LinearMap.ker d.toIntLinearMap := by
    intro x hx
    obtain ⟨n, hn⟩ := hx
    change d x = 0
    have h0 : (n.val : F) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero n.property)
    apply (mul_eq_zero.mp (show (n.val : F) * d x = 0 from ?_)).resolve_left h0
    rw [← zsmul_eq_mul, ← map_zsmul, show n.val • x = 0 from hn, map_zero]
  have hd : (Submodule.torsion ℤ G).liftQ d.toIntLinearMap hk = 0 := by
    apply e₀.ext
    intro i
    rw [← hp i]
    exact sub_eq_zero.mpr (h i)
  intro x
  exact sub_eq_zero.mp (DFunLike.congr_fun hd ((Submodule.torsion ℤ G).mkQ x))

theorem rankCompatible (e : Module.Basis I F W) (P : I → G)
    (ι : G →+ W) (hi : ∀ i, ι (P i) = e i)
    (e₀ : Module.Basis I ℤ (G ⧸ Submodule.torsion ℤ G))
    (hp : ∀ i, (Submodule.torsion ℤ G).mkQ (P i) = e₀ i)
    (η : G → G → F) (ω : G → F)
    (ha : ∀ x y z, η (x + y) z = η x z + η y z)
    (hc : ∀ x y z, η x (y + z) = η x y + η x z)
    (hw : ∀ x y, ω (x + y) = ω x + ω y)
    (B : LinearMap.BilinForm F W) (f : W →ₗ[F] F)
    (hb : ∀ i j, B (e i) (e j) = η (P i) (P j))
    (hf : ∀ i, f (e i) = ω (P i)) :
    (∀ x y, B (ι x) (ι y) = η x y) ∧ ∀ x, f (ι x) = ω x := by
  constructor
  · intro x
    refine rankAddExt P e₀ hp (fun y => B (ι x) (ι y)) (η x)
      (by intros; simp only [map_add]) (hc x) ?_
    intro j
    refine rankAddExt P e₀ hp (fun z => B (ι z) (ι (P j))) (fun z => η z (P j))
      (by intros; simp only [map_add, LinearMap.add_apply]) (fun a b => ha a b (P j)) ?_ x
    intro i
    rw [hi, hi, hb]
  · exact rankAddExt P e₀ hp (fun x => f (ι x)) ω
      (by intros; simp only [map_add]) hw (by intro i; rw [hi, hf])

end Q484.Height

#print axioms Q484.Height.rankCompatible

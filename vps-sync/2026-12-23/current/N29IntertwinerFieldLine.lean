import Q484.Crystal.Descent
import Q484.JointCrystal.CMReferenceHodge

namespace Q484.JointCrystal
open Q484.Crystal
local notation "Mat₂" => Matrix (Fin 2) (Fin 2)

private theorem n29_project {F K : Type} [Field F] [Field K] [Algebra F K]
    (f : K →ₗ[F] F) (A B : Mat₂ F) (X : Mat₂ K)
    (h : X * A.map (algebraMap F K) = B.map (algebraMap F K) * X) :
    (X.map f).map (algebraMap F K) * A.map (algebraMap F K) =
      B.map (algebraMap F K) * (X.map f).map (algebraMap F K) := by
  have left (x : K) (a : F) : f (x * algebraMap F K a) = f x * a := by
    rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have right (a : F) (x : K) : f (algebraMap F K a * x) = a * f x := by
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  ext i j
  have e := congrArg (fun M : Mat₂ K => f (M i j)) h
  simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, left, right] at e
  simpa only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul] using
    congrArg (algebraMap F K) e

/-- The coordinate compositum has a normalized intertwiner. Evaluation at
the normalizing entry recovers the scalar of every solution over that field. -/
theorem n29_intertwiner_field_line (k : Type) {K ι : Type} [Field k] [Field K] [Algebra k K]
    (A B : ι → Mat₂ K) (hA : Submodule.span K (Set.range A) = ⊤)
    (X : Mat₂ K) (hd : X.det = 1) (hx : ∀ i, X * A i = B i * X) :
    let F := cmOperatorField k A ⊔ cmOperatorField k B
    let sol := fun Y : Mat₂ ↥F => ∀ i,
      Y.map (algebraMap F K) * A i = B i * Y.map (algebraMap F K)
    ∃ (u v : Fin 2) (Y : Mat₂ ↥F), Y u v = 1 ∧ Y ≠ 0 ∧ sol Y ∧
      ∀ Z : Mat₂ ↥F, sol Z ↔ Z = Z u v • Y := by
  intro F sol
  have ma : ∀ i u v, A i u v ∈ F := by
    intro i u v
    have h : cmOperatorField k A ≤ F := le_sup_left
    apply h
    unfold cmOperatorField
    apply IntermediateField.subset_adjoin
    exact ⟨(i,u,v),rfl⟩
  have mb : ∀ i u v, B i u v ∈ F := by
    intro i u v
    have h : cmOperatorField k B ≤ F := le_sup_right
    apply h
    unfold cmOperatorField
    apply IntermediateField.subset_adjoin
    exact ⟨(i,u,v),rfl⟩
  have nz : ∃ u v, X u v ≠ 0 := by
    by_contra! h
    have he : X = 0 := by ext i j; exact h i j
    simp [he] at hd
  obtain ⟨u,v,huv⟩ := nz
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ↥F huv
  let Y : Mat₂ ↥F := X.map f
  have hy : Y u v = 1 := hf
  have hy0 : Y ≠ 0 := by
    intro h
    rw [h, Matrix.zero_apply] at hy
    exact zero_ne_one hy
  have hY : sol Y := by
    intro i
    exact n29_project f (Matrix.of fun a b => ⟨A i a b, ma i a b⟩)
      (Matrix.of fun a b => ⟨B i a b, mb i a b⟩) X (hx i)
  refine ⟨u,v,Y,hy,hy0,hY,?_⟩
  have unitX : IsUnit X.det := by rw [hd]; exact isUnit_one
  obtain ⟨c,hc⟩ := quaternion_intertwiner_scalar A B hA
    (Y.map (algebraMap F K)) X unitX hY hx
  have ec (i j : Fin 2) : algebraMap F K (Y i j) = c * X i j :=
    congrArg (fun M : Mat₂ K => M i j) hc
  intro Z
  constructor
  · intro hZ
    obtain ⟨d,hD⟩ := quaternion_intertwiner_scalar A B hA
      (Z.map (algebraMap F K)) X unitX hZ hx
    have ed (i j : Fin 2) : algebraMap F K (Z i j) = d * X i j :=
      congrArg (fun M : Mat₂ K => M i j) hD
    have hc1 : c * X u v = 1 := by rw [← ec,hy,map_one]
    apply Matrix.ext
    intro i j
    rw [Matrix.smul_apply, smul_eq_mul]
    apply (algebraMap F K).injective
    rw [map_mul,ed,ed,ec]
    calc
      _ = d * X i j * (c * X u v) := by rw [hc1,mul_one]
      _ = _ := by ring
  · intro hZ i
    have he : Z.map (algebraMap F K) =
        algebraMap F K (Z u v) • Y.map (algebraMap F K) := by
      calc
        _ = (Z u v • Y).map (algebraMap F K) := congrArg (fun W : Mat₂ ↥F =>
          W.map (algebraMap F K)) hZ
        _ = _ := by ext a b; simp only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_mul]
    rw [he,smul_mul_assoc,mul_smul_comm,hY i]

#print axioms n29_intertwiner_field_line
end Q484.JointCrystal

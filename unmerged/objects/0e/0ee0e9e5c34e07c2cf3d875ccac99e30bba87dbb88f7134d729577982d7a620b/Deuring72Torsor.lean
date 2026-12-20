import Q484.Crystal.TraceBranchOps

namespace Q484.CrystalFull
open scoped TensorProduct

theorem deuring72_branch_scalar {B R ι : Type*} [CommRing B] [CommRing R] [Algebra B R]
    (b : Module.Basis ι B R) (i : ι) (x : R)
    (h : x ⊗ₜ[B] (1 : R) = (1 : R) ⊗ₜ[B] x) :
    ∃! c : B, algebraMap B R c = x := by
  let f : R →ₗ[B] B := (b.coord i).comp (LinearMap.mul B R (b i))
  have h1 : f 1 = 1 := by
    classical
    simp [f, Module.Basis.coord_apply]
  have ret (c : B) : f (algebraMap B R c) = c := by
    rw [show algebraMap B R c = c • (1 : R) by simp [Algebra.smul_def], map_smul, h1]
    simp
  refine ⟨f x, ?_, fun c hc => (ret c).symm.trans (congrArg f hc)⟩
  have e := congrArg (fun z : R ⊗[B] R => TensorProduct.lid B R (f.rTensor R z)) h
  simpa [h1, Algebra.smul_def] using e

theorem deuring72_torsor_scalar {B R H ι : Type*} [CommRing B] [CommRing R]
    [CommRing H] [Algebra B R] [Algebra B H]
    (b : Module.Basis ι B R) (i : ι) (e : R ⊗[B] R ≃ₐ[B] R ⊗[B] H)
    (fst : ∀ x : R, e (x ⊗ₜ[B] (1 : R)) = x ⊗ₜ[B] (1 : H))
    (x : R) (inv : e ((1 : R) ⊗ₜ[B] x) = x ⊗ₜ[B] (1 : H)) :
    ∃! c : B, algebraMap B R c = x :=
  deuring72_branch_scalar b i x (e.injective ((fst x).trans inv.symm))

theorem deuring72_torsor_product {B G H : Type*} [CommRing B] [CommRing H] [Algebra B H]
    {R : G → Type*} [∀ j, CommRing (R j)] [∀ j, Algebra B (R j)]
    {ι : G → Type*} (b : ∀ j, Module.Basis (ι j) B (R j)) (i : ∀ j, ι j)
    (e : ∀ j, R j ⊗[B] R j ≃ₐ[B] R j ⊗[B] H)
    (fst : ∀ j (x : R j), e j (x ⊗ₜ[B] (1 : R j)) = x ⊗ₜ[B] (1 : H))
    (x : ∀ j, R j) :
    (∀ j, e j ((1 : R j) ⊗ₜ[B] x j) = x j ⊗ₜ[B] (1 : H)) ↔
    ∃! c : G → B, ∀ j, algebraMap B (R j) (c j) = x j := by
  constructor
  · intro inv
    have h := fun j => deuring72_torsor_scalar (b j) (i j) (e j) (fst j) (x j) (inv j)
    choose c hc using fun j => (h j).exists
    exact ⟨c,hc,fun y hy => funext fun j => (h j).unique (hy j) (hc j)⟩
  · rintro ⟨c,hc,_⟩ j
    rw [← hc j, ← fst j]
    apply congrArg (e j)
    rw [show algebraMap B (R j) (c j) = c j • (1 : R j) by simp [Algebra.smul_def],
      TensorProduct.smul_tmul]

#print axioms deuring72_torsor_product
end Q484.CrystalFull




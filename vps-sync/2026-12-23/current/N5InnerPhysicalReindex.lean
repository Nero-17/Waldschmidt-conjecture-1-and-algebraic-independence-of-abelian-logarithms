import Q484.Compression.AssembleBox
import Q484.Compression.TaylorReindex
import Q484.Compression.BoxLayer
import N5FullToInnerQuotient

namespace Q484.Tensor
open Q484.Compression Q484.Smooth
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

private def n5JetRows (d J : ℕ) : JetIndex d J ≃ ↥(jetIndices d J) where
  toFun a := ⟨a.val,(mem_jetIndices d J a.val).mpr a.property⟩
  invFun b := ⟨b.val,(mem_jetIndices d J b.val).mp b.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def n5KeepSpectator (A B Z : Type) : ((A × B) × Z) ≃ ((A × Z) × B) where
  toFun x := ((x.1.1,x.2),x.1.2)
  invFun x := ((x.1.1,x.2),x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : BoxInputs Ξ X D κ W k m J d₀ N full q)

abbrev n5PhysicalInner (L : ℕ) :=
  {x : (RetainedBox full m J × (↥full → u.Λ)) × (W × (Fin k → Fin N)) //
    blockDegree fullᶜ x.1.1.val.val < J - L^k*m}

abbrev n5JetAmbient :=
  ((↥full → u.Λ × Fin m) × (W × (Fin k → Fin N))) × ↥(jetIndices (fullᶜ).card J)

abbrev n5ProjectedInner (L : ℕ) :=
  {z : n5JetAmbient u // z.2.val ∈ jetIndices (fullᶜ).card (J - L^k*m)}

def n5PhysicalReindex (L : ℕ) : n5PhysicalInner u L ≃ n5ProjectedInner u L := by
  let Z := W × (Fin k → Fin N)
  let a := (Equiv.prodComm (RetainedBox full m J) (↥full → u.Λ)).trans
    (taylorReindex u.Λ full m J)
  let e := ((Equiv.prodCongr a (Equiv.refl Z)).trans
      (n5KeepSpectator (↥full → u.Λ × Fin m) (JetIndex (fullᶜ).card J) Z)).trans
    (Equiv.prodCongr (Equiv.refl _) (n5JetRows (fullᶜ).card J))
  refine e.subtypeEquiv ?_
  intro x
  change blockDegree fullᶜ x.1.1.val.val < J - L^k*m ↔
    (retainedBoxEquiv full m J x.1.1).2.val ∈ jetIndices (fullᶜ).card (J - L^k*m)
  rw [mem_jetIndices,← retainedBoxEquiv_degree full m J x.1.1] <;> rfl

theorem n5InnerPhysicalReindex (L : ℕ)
    {K E T : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup T] [Module K T] (box : Submodule K E) (direction : T)
    (differential : T →ₗ[K] (E →ₗ[K] (n5JetAmbient u → K))) :
    let e := n5PhysicalReindex u L
    let tensor := (differential direction).comp box.subtype
    let allRows := LinearMap.pi (fun z : n5ProjectedInner u L =>
      (LinearMap.proj z.val : (n5JetAmbient u → K) →ₗ[K] K).comp tensor)
    let S := LinearMap.ker allRows
    let physical := LinearMap.pi (fun x : n5PhysicalInner u L =>
      (LinearMap.proj (e x).val : (n5JetAmbient u → K) →ₗ[K] K).comp tensor)
    (∀ x, (e x).val.1.1 = (fun i => (x.val.1.2 i,
        (retainedBoxEquiv full m J x.val.1.1).1 i)) ∧
      (e x).val.1.2 = x.val.2 ∧
      (e x).val.2.val = (retainedBoxEquiv full m J x.val.1.1).2.val) ∧
    (∀ z, (e.symm z).val.1.2 = (fun i => (z.val.1.1 i).1) ∧
      (e.symm z).val.2 = z.val.1.2 ∧
      (e.symm z).val.1.1 = (retainedBoxEquiv full m J).symm
        (fun i => (z.val.1.1 i).2,
          ⟨z.val.2.val,(mem_jetIndices _ _ _).mp z.val.2.property⟩)) ∧
    (∀ (v : box) x, physical v x = differential direction v.val (e x).val) ∧
    (∀ (v : box) z, physical v (e.symm z) = allRows v z) ∧
    LinearMap.ker physical = S := by
  intro e tensor allRows S physical
  have ev (v : box) (x : n5PhysicalInner u L) : physical v x = allRows v (e x) := rfl
  have back (v : box) (z : n5ProjectedInner u L) : physical v (e.symm z) = allRows v z := by
    rw [ev,e.apply_symm_apply]
  refine ⟨fun _ => ⟨rfl,rfl,rfl⟩,fun _ => ⟨rfl,rfl,rfl⟩,fun _ _ => rfl,back,?_⟩
  apply le_antisymm
  · intro v hv
    have hz := LinearMap.mem_ker.mp hv
    change v ∈ LinearMap.ker allRows
    apply LinearMap.mem_ker.mpr
    funext z
    exact (back v z).symm.trans (congrFun hz (e.symm z))
  · intro v hv
    have hz : allRows v = 0 := LinearMap.mem_ker.mp hv
    apply LinearMap.mem_ker.mpr
    funext x
    exact (ev v x).trans (congrFun hz (e x))

#print axioms n5PhysicalReindex
#print axioms n5InnerPhysicalReindex
end
end Q484.Tensor

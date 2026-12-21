import Q484.Height.SchemeFibre
import Q484.SingleCrystal.WindowTorusGroup
import Q484.HeightFull.LineKernel

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Katz
open Q484.Height Q484.Mixed Q484.JointCrystal
attribute [local instance] WindowTorus.group WindowTorus.comm
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true
variable (I : Type) [IsEmpty I] [LinearOrder I] [Fintype I]
  {K : Type} [Field K] (B : Over (Spec (.of K))) [GrpObj B]

structure Entry77EmptyPullback where
  G : Over (Spec (.of K))
  [group : GrpObj G]
  [comm : IsCommMonObj G]
  [finiteType : LocallyOfFiniteType G.hom]
  S : PairIndex I → Over (Spec (.of K))
  f : ∀ j, S j ⟶ B
  u : G ⟶ (∏ᶜ fun _ : I => B)
  v : G ⟶ (∏ᶜ S)
  sq : IsPullback u v (fibreBaseArrow I B) (fibreTupleArrow f)
  [sGroup : ∀ j, GrpObj (S j)]
  [sComm : ∀ j, IsCommMonObj (S j)]
  [fMon : ∀ j, IsMonHom (f j)]
  [uMon : ∀ k, IsMonHom (u ≫ Pi.π (fun _ : I => B) k)]
  [vMon : ∀ j, IsMonHom (v ≫ Pi.π S j)]
  i : ∀ j, schemeTorus K Unit ⟶ S j
  [iMono : ∀ j, Mono (i j)]
  [iMon : ∀ j, IsMonHom (i j)]

def entry77EmptyPullback : Entry77EmptyPullback I B := by
  let G := Over.mk (𝟙 (Spec (.of K)))
  letI group : GrpObj G := {
    one := lineBase _
    mul := lineBase _
    inv := lineBase _
    one_mul := lineBase_unique _ _
    mul_one := lineBase_unique _ _
    mul_assoc := lineBase_unique _ _
    left_inv := lineBase_unique _ _
    right_inv := lineBase_unique _ _ }
  letI comm : IsCommMonObj G := ⟨lineBase_unique _ _⟩
  haveI ft : LocallyOfFiniteType G.hom := by
    change LocallyOfFiniteType (𝟙 (Spec (.of K)))
    infer_instance
  haveI : IsEmpty (PairIndex I) := ⟨fun j => isEmptyElim j.val.1⟩
  let S : PairIndex I → Over (Spec (.of K)) := fun _ => G
  let f : ∀ j, S j ⟶ B := fun j => isEmptyElim j
  let u : G ⟶ (∏ᶜ fun _ : I => B) := Pi.lift fun k => isEmptyElim k
  let v : G ⟶ (∏ᶜ S) := Pi.lift fun j => isEmptyElim j
  refine {
    G := G, group := group, comm := comm, finiteType := ft,
    S := S, f := f, u := u, v := v, sq := ?_,
    sGroup := fun _ => group, sComm := fun _ => comm,
    fMon := fun j => isEmptyElim j, uMon := fun k => isEmptyElim k,
    vMon := fun j => isEmptyElim j, i := fun j => isEmptyElim j,
    iMono := fun j => isEmptyElim j, iMon := fun j => isEmptyElim j }
  have w : u ≫ fibreBaseArrow I B = v ≫ fibreTupleArrow f := by
    apply Pi.hom_ext
    exact fun j => isEmptyElim j
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk w (fun s => lineBase s.pt)
    ?_ ?_ (fun _ _ _ _ => lineBase_unique _ _))
  · intro s
    apply Pi.hom_ext
    exact fun k => isEmptyElim k
  · intro s
    apply Pi.hom_ext
    exact fun j => isEmptyElim j

#print axioms entry77EmptyPullback

section
attribute [local instance] Entry77EmptyPullback.group Entry77EmptyPullback.comm
  Entry77EmptyPullback.finiteType Entry77EmptyPullback.sGroup Entry77EmptyPullback.sComm
  Entry77EmptyPullback.fMon Entry77EmptyPullback.uMon Entry77EmptyPullback.vMon
  Entry77EmptyPullback.iMono Entry77EmptyPullback.iMon

example (h : Entry77EmptyPullback I B) :
    IsCommMonObj h.G ∧ LocallyOfFiniteType h.G.hom ∧
    (∀ j, IsCommMonObj (h.S j)) ∧ (∀ j, IsMonHom (h.f j)) ∧
    (∀ k, IsMonHom (h.u ≫ Pi.π (fun _ : I => B) k)) ∧
    (∀ j, IsMonHom (h.v ≫ Pi.π h.S j)) ∧ (∀ j, Mono (h.i j)) ∧
    (∀ j, IsMonHom (h.i j)) :=
  ⟨inferInstance, inferInstance, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => inferInstance, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => inferInstance⟩
end
end
end Q484.Katz

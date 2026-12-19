import Q484.SingleCrystal.ChainVectorModel
import Q484.HeightFull.MarkedTorsion

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.JointCrystal Q484.Height
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency true

theorem rankArchGeneratedRestriction {K F I G : Type} [Field K] [NumberField K]
    [Field F] [CharZero F] [Algebra K F] [AddCommGroup G] {N : ℕ} [NeZero N]
    (V : ManyNodeVectorModel K) (π : I → G →+ V.A.pointsOver F)
    (pv : G →+ (I → V.E.ambientPoints F)) (P₀ Q : G) (hQ : N • Q = P₀)
    (hproj : ∀ x i, V.E.project _ (pv x i) = π i x) :
    let U := AddSubgroup.zmultiples Q ⊔ killedBy N G
    ∃ (R : U) (h : I → U →+ V.E.ambientPoints F),
      R.val = P₀ ∧ (∀ i x, h i x = pv x.val i) ∧
      (∀ i r, V.E.project _ (h i r) = π i r.val) ∧ N • Q = R.val ∧
      (∀ i x, N • x = 0 → π i x.val = 0 → h i x = 0) := by
  intro U
  have hq : Q ∈ U := (show AddSubgroup.zmultiples Q ≤ U from le_sup_left)
    (AddSubgroup.mem_zmultiples Q)
  have hr : P₀ ∈ U := hQ ▸ U.nsmul_mem hq N
  let h : I → U →+ V.E.ambientPoints F := fun i =>
    { toFun := fun x => pv x.val i
      map_zero' := congrFun (map_zero pv) i
      map_add' := fun a b => congrFun (map_add pv a.val b.val) i }
  refine ⟨⟨P₀,hr⟩,h,rfl,fun _ _ => rfl,fun i r => hproj r.val i,hQ,?_⟩
  intro i x hx hz
  have hn : N • h i x = 0 := by rw [← map_nsmul,hx,map_zero]
  have hp : V.E.project _ (h i x) = 0 := (hproj x.val i).trans hz
  have eq : (⟨h i x,hn⟩ : killedBy N (V.E.ambientPoints F)) = 0 := by
    apply (markedTorsionBijective V.E V.e F N (NeZero.pos N)).1
    rw [map_zero]
    exact Subtype.ext hp
  exact congrArg Subtype.val eq

#print axioms rankArchGeneratedRestriction
end Q484.HeightFull

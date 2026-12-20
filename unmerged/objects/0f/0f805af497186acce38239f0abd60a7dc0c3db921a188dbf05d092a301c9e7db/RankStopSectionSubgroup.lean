import Q484.HeightFull.RankArchGeneratedAmbient
namespace Q484.HeightFull
open Q484.Height Q484.Geometry CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
variable {G Γ : Type} [AddCommGroup G] [Group Γ] [DistribMulAction Γ G]
    (N : ℕ) (Q : G)
local notation "U" => (AddSubgroup.zmultiples Q ⊔ killedBy N G)
theorem rankStopSectionMem (fixed : ∀ g : Γ, g • (N • Q) = N • Q)
    (g : Γ) (x : ↥U) : g • x.val ∈ U := by
  obtain ⟨a,ha,b,hb,hx⟩ := AddSubgroup.mem_sup.mp x.property
  obtain ⟨m,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ha
  change N • b = 0 at hb
  refine AddSubgroup.mem_sup.mpr ⟨_,AddSubgroup.mem_zmultiples_iff.mpr ⟨m,rfl⟩,
    g • x.val - m • Q,?_,by abel⟩
  change N • (g • x.val - m • Q) = 0
  rw [← hx,smul_sub,← smul_comm g N,smul_add,hb,add_zero,smul_comm N m,
    smul_comm g m,fixed,sub_self]

def rankStopSectionAction (fixed : ∀ g : Γ, g • (N • Q) = N • Q) :
    DistribMulAction Γ ↥U where
  smul g x := ⟨g • x.val,rankStopSectionMem N Q fixed g x⟩
  one_smul x := Subtype.ext (one_smul Γ x.val)
  mul_smul a b x := Subtype.ext (mul_smul a b x.val)
  smul_zero g := Subtype.ext (smul_zero g : g • (0:G) = 0)
  smul_add g x y := Subtype.ext (smul_add g x.val y.val)

noncomputable def rankStopSectionTorsion :
    killedBy N ↥U ≃+ killedBy N G :=
  AddEquiv.ofBijective (torsionProjection N (U).subtype) (by
    constructor
    · exact fun _ _ h => Subtype.ext (Subtype.ext (congrArg Subtype.val h))
    · intro z
      have hz : z.val ∈ U := (le_sup_right : killedBy N G ≤ U) z.property
      exact ⟨⟨⟨z.val,hz⟩,show N • (⟨z.val,hz⟩ : ↥U) = 0 from Subtype.ext z.property⟩,rfl⟩)
#print axioms rankStopSectionAction
#print axioms rankStopSectionTorsion
end Q484.HeightFull


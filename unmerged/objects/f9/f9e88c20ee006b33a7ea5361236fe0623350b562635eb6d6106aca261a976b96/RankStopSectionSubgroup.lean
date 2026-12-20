import Q484.Geometry.Galois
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
    · exact fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : killedBy N G => z.val) h))
    · intro z
      have hz : z.val ∈ U := (le_sup_right : killedBy N G ≤ U) z.property
      exact ⟨⟨⟨z.val,hz⟩,show N • (⟨z.val,hz⟩ : ↥U) = 0 from Subtype.ext z.property⟩,rfl⟩)
#print axioms rankStopSectionAction
#print axioms rankStopSectionTorsion
theorem rankStopSectionEquivariant {K F : Type} [Field K] [Field F] [CharZero F]
    [Algebra K F] [DistribMulAction (F ≃ₐ[K] F) G]
    {A : AbelianVariety K} (E : VectorExtension A) (pos : 0 < N)
    (fixed : ∀ g : F ≃ₐ[K] F, g • (N • Q) = N • Q)
    (π : G →+ A.pointsOver F) (eq : ∀ (g : F ≃ₐ[K] F) z, π (g • z) = g • π z)
    (h : ↥U →+ E.ambientPoints F) (proj : ∀ x, E.project _ (h x) = π x.val)
    (R : ↥U) (hr : R.val = N • Q) (hf : ∀ g : F ≃ₐ[K] F, g • h R = h R) :
    letI := rankStopSectionAction N Q fixed
    ∀ (g : F ≃ₐ[K] F) x, h (g • x) = g • h x := by
  letI := rankStopSectionAction N Q fixed
  intro g x
  have hf' : g • R = R := Subtype.ext (by change g • R.val = R.val; rw [hr,fixed])
  obtain ⟨a,ha,b,hb,hx⟩ := AddSubgroup.mem_sup.mp x.property
  obtain ⟨m,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ha
  change N • b = 0 at hb
  have hx' : N • x = m • R := by
    apply Subtype.ext
    change N • x.val = m • R.val
    rw [← hx,smul_add,hb,add_zero,smul_comm N m,hr]
  let T := Over.mk (fieldSpecMap K F)
  have hz : h (g • x) - g • h x ∈ (E.project T).ker := by
    change E.project T _ = 0
    rw [map_sub,proj,sub_eq_zero]
    change π (g • x.val) = _
    rw [eq,← proj]
    rfl
  have ht : N • (h (g • x) - g • h x) = 0 := by
    rw [smul_sub,← map_nsmul,← smul_comm g N,← smul_comm g N,← map_nsmul,hx',
      smul_comm g m,hf',map_zsmul,smul_comm g m,hf,sub_self]
  rw [E.project_kernel] at hz
  obtain ⟨v,hv⟩ := hz
  rw [← hv,← map_nsmul,← map_zero (E.kernel T)] at ht
  have hv0 := E.faithful T ht
  apply sub_eq_zero.mp
  rw [← hv]
  suffices v = 0 by rw [this,map_zero]
  funext i
  let e := (Scheme.ΓSpecIso (.of F)).commRingCatIsoToRingEquiv.toAddEquiv
  apply e.injective
  have hi := congrArg (fun w => e (w i)) hv0
  change e (N • v i) = e 0 at hi
  rw [map_nsmul,map_zero,nsmul_eq_mul] at hi
  exact ((mul_eq_zero.mp hi).resolve_left (Nat.cast_ne_zero.mpr pos.ne')).trans (map_zero e).symm
#print axioms rankStopSectionEquivariant
end Q484.HeightFull






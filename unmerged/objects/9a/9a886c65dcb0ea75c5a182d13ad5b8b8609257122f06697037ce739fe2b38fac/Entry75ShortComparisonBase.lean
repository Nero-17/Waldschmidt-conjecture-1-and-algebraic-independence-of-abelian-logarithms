import Q484.JointCrystal.Entry75Reference
import Q484.CrystalFull.TransportVerticalActionTransfer
namespace Q484.JointCrystal
open Module Q484.Crystal Q484.CrystalFull
set_option maxHeartbeats 2200000
variable {F K N : Type} [Field F] [Field K] [CharZero K] [Algebra F K]
  [CharZero F] [DecidableEq F] [IsAlgClosed F] [AddCommGroup N] [Module K N]

theorem entry75ShortExtension (E : WeierstrassCurve F) [E.IsElliptic]
    (α : AddMonoid.End E.toAffine.Point)
    (U : Bool × Bool → MvPolynomial Bool F) (graph : represents E U α)
    (A : Matrix (Fin 2) (Fin 2) F) (lift : LiftShortAction E α A)
    (s : Basis (Fin 2) K N) (f : N →ₗ[K] N)
    (cols : ∀ j, f (s j) = ∑ i, algebraMap F K (A.transpose i j) • s i) :
    ∃ ι : transportH1 E →ₛₗ[algebraMap F K] N,
      s 0 = ι ((traceTransportBasis E.toAffine).equiv (1,0)) ∧
      s 1 = ι ((traceTransportBasis E.toAffine).equiv (-(E.b₂/12),1)) ∧
      ∀ [DecidableEq E.toAffine.FunctionField] (atlas : TraceAtlas E.toAffine)
        (pull : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField)
        (G : Module.End F (transportH1 E)), tracePullEval atlas α pull →
        transportCohomRealizes E E pull G → ∀ x, f (ι x) = ι (G x) := by
  let b := (traceTransportBasis E.toAffine).equiv
  let c := E.b₂ / 12
  let ι : transportH1 E →ₛₗ[algebraMap F K] N :=
    { toFun := fun x => algebraMap F K ((b.symm x).1 + c * (b.symm x).2) • s 0 +
          algebraMap F K (b.symm x).2 • s 1
      map_add' := by intros; simp [mul_add,add_smul]; abel
      map_smul' := by
        intros
        simp [smul_add, smul_smul,mul_add,mul_left_comm,mul_comm,mul_assoc] }
  have h0 : s 0 = ι (b (1,0)) := by simp [ι]
  have h1 : s 1 = ι (b (-c,1)) := by simp [ι]
  refine ⟨ι,h0,h1,?_⟩
  intro inst atlas pull G ev act x
  obtain ⟨j,B,u,H,ev',act',eq⟩ := lift
  have same := transport_vertical_atlas_unique E atlas B α U graph pull u ev ev'
  subst u
  have ge := transport_cohom_unique E E act act'
  subst H
  obtain ⟨r0,r1⟩ := shortRows75 b G c A eq
  have p0 : f (ι (b (1,0))) = ι (G (b (1,0))) := by
    rw [← h0,cols,Fin.sum_univ_two,r0,map_add,map_smulₛₗ,map_smulₛₗ,← h0,← h1]
    rfl
  have p1 : f (ι (b (-c,1))) = ι (G (b (-c,1))) := by
    rw [← h1,cols,Fin.sum_univ_two,r1,map_add,map_smulₛₗ,map_smulₛₗ,← h0,← h1]
    rfl
  obtain ⟨⟨y,z⟩,rfl⟩ := b.surjective x
  have dec : (y,z) = (y+c*z) • ((1,0) : F × F) + z • ((-c,1) : F × F) := by
    ext <;> simp <;> ring
  rw [dec]
  simp only [map_add,map_smul,map_smulₛₗ,p0,p1]

#print axioms entry75ShortExtension
end Q484.JointCrystal

import Q484.CrystalFull.TransportAvoidKernelMarked
import Q484.Crystal.TraceGeometricLaws
import Q484.Crystal.TraceAtlas
namespace Q484.Crystal
open Q484.CrystalFull
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true
theorem transport_original_comm {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (a : AddMonoid.End X) (ψ : AddMonoid.End Y) (red : X →+ Y)
    (comm : ∀ x, red (a x) = ψ (red x)) (n : ℕ) (x : X) :
    red ((a^n) x) = (ψ^n) (red x) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ',pow_succ']
    exact (comm _).trans (congrArg ψ ih)

theorem transport_original_pull {F k : Type*} [Field F] [DecidableEq F] [IsAlgClosed F] [Infinite F]
    [Field k] [DecidableEq k] [IsAlgClosed k] [Infinite k]
    (E E' : WeierstrassCurve F) [E.IsElliptic] [E'.IsElliptic]
    (D : WeierstrassCurve k) [D.IsElliptic]
    (a : AddMonoid.End E.toAffine.Point) (a' : AddMonoid.End E'.toAffine.Point)
    (ψ : AddMonoid.End D.toAffine.Point)
    (T T' : Bool × Bool → MvPolynomial Bool F) (g : represents E T a) (g' : represents E' T' a')
    (rat : TraceRationalMap ψ) (ne : ψ ≠ 0)
    (red : E.toAffine.Point →+ D.toAffine.Point) (red' : E'.toAffine.Point →+ D.toAffine.Point)
    (comm : ∀ x, red (a x) = ψ (red x)) (comm' : ∀ x, red' (a' x) = ψ (red' x)) :
    ∃ (_ : DecidableEq E.toAffine.FunctionField) (_ : DecidableEq E'.toAffine.FunctionField)
      (_ : DecidableEq D.toAffine.FunctionField)
      (A : TraceAtlas E.toAffine) (A' : TraceAtlas E'.toAffine) (B : TraceAtlas D.toAffine)
      (w : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField)
      (w' : E'.toAffine.FunctionField →ₐ[F] E'.toAffine.FunctionField)
      (pull : D.toAffine.FunctionField →ₐ[k] D.toAffine.FunctionField),
      tracePullEval A a w ∧ tracePullEval A' a' w' ∧ tracePullEval B ψ pull ∧
      tracePullEval A (a^1) w ∧ tracePullEval A' (a'^1) w' ∧ tracePullEval B (ψ^1) pull ∧
      (∀ n : ℕ, ∀ x, red ((a^n) x) = (ψ^n) (red x)) ∧
      (∀ n : ℕ, ∀ x, red' ((a'^n) x) = (ψ^n) (red' x)) := by
  classical
  letI : Infinite E.toAffine.Point := infinite_affine_points _
  letI : Infinite E'.toAffine.Point := infinite_affine_points _
  letI : Infinite D.toAffine.Point := infinite_affine_points _
  letI := finite_kernel_of_graph g
  letI := finite_kernel_of_graph g'
  letI := trace_rational_finite ψ rat ne (trace_two_surjective_auto D.toAffine)
  obtain ⟨A⟩ := trace_atlas E.toAffine
  obtain ⟨A'⟩ := trace_atlas E'.toAffine
  obtain ⟨B⟩ := trace_atlas D.toAffine
  obtain ⟨w,hw⟩ := (trace_rational_map_iff A A a).mp (rational_of_graph E a T g)
  obtain ⟨w',hw'⟩ := (trace_rational_map_iff A' A' a').mp (rational_of_graph E' a' T' g')
  obtain ⟨pull,hp⟩ := (trace_rational_map_iff B B ψ).mp rat
  exact ⟨inferInstance,inferInstance,inferInstance,A,A',B,w,w',pull,hw,hw',hp,
    (congrArg (fun z : AddMonoid.End E.toAffine.Point => tracePullEval A z w) (pow_one a)).mpr hw,
    (congrArg (fun z : AddMonoid.End E'.toAffine.Point => tracePullEval A' z w') (pow_one a')).mpr hw',
    (congrArg (fun z : AddMonoid.End D.toAffine.Point => tracePullEval B z pull) (pow_one ψ)).mpr hp,
    transport_original_comm a ψ red comm,transport_original_comm a' ψ red' comm'⟩
#print axioms transport_original_pull
end Q484.Crystal

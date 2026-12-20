import Q484.CrystalFull.TransportAvoidKernelPullAction
import Q484.CrystalFull.LiftValuation
import Q484.CrystalFull.LiftFromPoints
import Q484.Crystal.TraceEndRing
namespace Q484.Crystal
open Q484.CrystalFull Filter IsLocalRing

theorem transport_vertical_power_graph {k : Type*} [Field k] [DecidableEq k] [IsAlgClosed k] [Infinite k]
    (E : WeierstrassCurve k) [E.IsElliptic] (a : AddMonoid.End E.toAffine.Point)
    (rat : TraceRationalMap a) [Finite a.ker] (n : ℕ) :
    ∃ U : Bool × Bool → MvPolynomial Bool k, represents E U (a^n) := by
  have tend (m : ℕ) : Tendsto (a^m : AddMonoid.End E.toAffine.Point) cofinite cofinite := by
    induction m with
    | zero => rw [pow_zero]; exact tendsto_id
    | succ m ih =>
      rw [pow_succ']
      exact (trace_kernel_cofinite a).comp ih
  have h : TraceRationalMap (a^n) :=
    (traceEndRing E.toAffine).pow_mem (show a ∈ traceEndRing E.toAffine from rat) n
  obtain ⟨P,Q,H⟩ := h
  refine ⟨fun x => if x.1 then Q x.2 else P x.2,?_⟩
  unfold represents
  have nz : ∀ᶠ z in cofinite, z ∈ affineOpen E.toAffine := affineOpen_finite _
  filter_upwards [nz,(tend n).eventually nz,H] with z hz hu he
  exact ⟨hz,fun b => (he b).1,hu,fun b => (he b).2.symm⟩

set_option maxHeartbeats 1800000 in
theorem transport_vertical_marked {F : Type*} [Field F] [DecidableEq F] [Infinite F] [IsAlgClosed F]
    (O : ValuationSubring F) [DecidableEq (ResidueField O)] [Infinite (ResidueField O)]
    (E : WeierstrassCurve F) [E.IsElliptic] (D : WeierstrassCurve (ResidueField O)) [D.IsElliptic]
    (a : AddMonoid.End E.toAffine.Point) (β : AddMonoid.End D.toAffine.Point)
    (T : Bool × Bool → MvPolynomial Bool F) (g : represents E T a)
    (rat : TraceRationalMap β) (ne : β ≠ 0)
    (red : E.toAffine.Point →+ D.toAffine.Point) (sur : Function.Surjective red)
    (spec : TracePointResidue (B := ↥O) O.toSubring.subtype (residue O) E D red)
    (comm : ∀ n : ℕ, ∀ x, red ((a^n) x) = (β^n) (red x)) :
    affineReduction (R := ↥O) (algebraMap O F) (residue O) E.toAffine D.toAffine red ∧
    ∀ n : ℕ, ∃ U : Bool × Bool → MvPolynomial Bool O,
      represents E (MvPolynomial.map (algebraMap O F) ∘ U) (a^n) ∧
      represents D (MvPolynomial.map (residue O) ∘ U) (β^n) := by
  letI := trace_residue_closed O
  letI : Infinite E.toAffine.Point := infinite_affine_points _
  letI := finite_kernel_of_graph g
  letI := trace_rational_finite β rat ne (trace_two_surjective_auto D.toAffine)
  have ar := affine_reduction_of_residue (R := ↥O) _ _ _ _ _ spec
  refine ⟨ar,fun n => ?_⟩
  obtain ⟨S,hS⟩ := transport_vertical_power_graph E a (rational_of_graph E T a g) n
  obtain ⟨V,hV⟩ := transport_vertical_power_graph D β rat n
  unfold represents at hV
  exact integral_graph_of_point_reduction O E D red sur ar (a^n) (β^n)
    (comm n) (hV.mono fun _ h => h.2.2.1) S hS
#print axioms transport_vertical_marked
end Q484.Crystal

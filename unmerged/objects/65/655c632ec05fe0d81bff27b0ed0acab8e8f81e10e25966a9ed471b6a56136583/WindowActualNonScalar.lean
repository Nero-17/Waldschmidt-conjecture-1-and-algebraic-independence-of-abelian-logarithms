import Q484.JointCrystal.Entry75GeometricDual
import Q484.JointCrystal.Entry75PrimeDegree
namespace Q484.JointCrystal
open Q484.Crystal WeierstrassCurve.Affine Polynomial
open scoped Classical
set_option maxHeartbeats 2800000
set_option Elab.async false

private theorem windowTwoPoint {k : Type} [Field k] [IsAlgClosed k] [DecidableEq k]
    (E : WeierstrassCurve.Affine k) [E.IsElliptic] (h2 : (2:k) ≠ 0) :
    ∃ x : E.Point, x ≠ 0 ∧ (2:ℕ) • x = 0 := by
  have h4 : (4:k) ≠ 0 := by rw [show (4:k) = 2*2 by ring]; exact mul_ne_zero h2 h2
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root
    (C (4:k) * X ^ 3 + C (4 * E.a₂ + E.a₁^2) * X ^ 2 +
      C (4 * E.a₄ + 2*E.a₁*E.a₃) * X + C (4 * E.a₆ + E.a₃^2))
    (by rw [degree_cubic h4]; norm_num)
  simp only [IsRoot,eval_add,eval_mul,eval_C,eval_pow,eval_X] at hx
  let y := -(E.a₁*x+E.a₃)/2
  have hy : E.Nonsingular x y := by
    apply E.equation_iff_nonsingular.mp
    rw [E.equation_iff]
    unfold y
    field_simp
    linear_combination -hx
  refine ⟨Point.some x y hy,?_⟩
  constructor
  · intro he
    cases he
  rw [two_nsmul,← eq_neg_iff_add_eq_zero,Point.neg_some,Point.some.injEq,negY]
  refine ⟨rfl,?_⟩
  unfold y
  field_simp
  <;> ring

private theorem windowNoAnnihilator {G : Type} [AddCommGroup G]
    (sur : Function.Surjective (fun x : G => (2:ℕ) • x))
    (point : ∃ x : G, x ≠ 0 ∧ (2:ℕ) • x = 0) (n : ℕ)
    (h : ∀ x : G, n • x = 0) : n = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · exact hn
    obtain ⟨x,hx,h₂⟩ := point
    rcases Nat.even_or_odd n with ⟨m,hm⟩|⟨m,hm⟩
    · have e : m = 0 := by
        apply ih m (by omega)
        intro y
        obtain ⟨a,rfl⟩ := sur y
        rw [← mul_smul,show m*2=n by omega,h]
      omega
    · have he := h x
      rw [hm,add_smul,one_smul,mul_comm,mul_smul,h₂,smul_zero,zero_add] at he
      exact (hx he).elim

theorem windowPrimeNonScalar {k : Type} [Field k] [IsAlgClosed k] [DecidableEq k]
    (p : ℕ) [Fact p.Prime] (E : WeierstrassCurve k) [E.IsElliptic] (h2 : (2:k) ≠ 0)
    [DecidableEq E.toAffine.FunctionField] (atlas : TraceAtlas E.toAffine)
    (dual : AddMonoid.End ↥(traceEndRing E.toAffine)) (law : Entry75DualLaw E atlas dual)
    (β : AddMonoid.End E.toAffine.Point)
    (u : E.toAffine.FunctionField →ₐ[k] E.toAffine.FunctionField) (ev : tracePullEval atlas β u)
    (deg : entry75PullDegree E u = p) : ∀ n : ℤ, ∃ x, β x ≠ n • x := by
  intro n
  by_contra! h
  let S := traceEndRing E.toAffine
  have eb : (n • (1 : ↥S)).val = β := by
    ext x
    exact (h x).symm
  have eq := law (n • (1 : ↥S)) u (by rw [eb]; exact ev)
  rw [deg,map_zsmul,entry75GeometricDualOne E atlas dual law,smul_mul_assoc,one_mul,
    smul_smul] at eq
  have kill (x : E.toAffine.Point) : (n*n-(p:ℤ)) • x = 0 := by
    rw [sub_smul,sub_eq_zero,natCast_zsmul]
    exact congrArg (fun z : ↥S => z.val x) eq
  have nz := windowNoAnnihilator (trace_two_surjective_auto E.toAffine)
    (windowTwoPoint E.toAffine h2) (n*n-(p:ℤ)).natAbs (fun x => by
      rw [← natCast_zsmul, Int.natCast_natAbs,abs_eq_max_neg]
      rcases max_choice (n*n-(p:ℤ)) (-(n*n-(p:ℤ))) with e|e
      · rw [e,kill]
      · rw [e,neg_smul,kill,neg_zero])
  have en := sub_eq_zero.mp (Int.natAbs_eq_zero.mp nz)
  have es : p = n.natAbs*n.natAbs := by
    rw [← Int.natAbs_mul,en,Int.natAbs_natCast]
  exact (Fact.out : p.Prime).not_isSquare ⟨n.natAbs,es⟩

#print axioms windowPrimeNonScalar
end Q484.JointCrystal

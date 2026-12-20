import Q484.Crystal.TraceLocalDenominator
import Q484.Crystal.TraceGlobalRing

namespace Q484.Crystal
variable {L U : Type*} [Field L] [Field U] [Algebra L U]
  (R : Subalgebra L U)

theorem transport_pair_outside (m : Ideal R) (hm : m.IsMaximal)
    (f : U →ₐ[L] LaurentSeries L)
    (residue : ∀ a : R, a ∈ m ↔ (f (a : U)).coeff 0 = 0)
    (regular : ∀ a : R, 0 ≤ (f (a : U)).order)
    (valuation : ∀ w : U, (∃ d : R, d ∉ m ∧ (d : U)*w ∈ R) ∨
      (∃ d : R, d ∉ m ∧ (d : U)*w⁻¹ ∈ R))
    (x y : U) (h : 0 ≤ (f x).order ∧ 0 ≤ (f y).order) :
    ¬ traceDenominatorIdeal R x ⊓ traceDenominatorIdeal R y ≤ m := by
  obtain ⟨a,ha,ax⟩ := trace_local_denominator R m f residue regular valuation x h.1
  obtain ⟨b,hb,by'⟩ := trace_local_denominator R m f residue regular valuation y h.2
  intro sub
  apply (hm.isPrime.mem_or_mem (show a*b ∈ m from sub ?_)).elim ha hb
  constructor
  · exact Ideal.mul_mem_right b _ (show a ∈ traceDenominatorIdeal R x from ax)
  · exact Ideal.mul_mem_left _ a (show b ∈ traceDenominatorIdeal R y from by')

theorem transport_complement {P : Type*} (F : P → U →ₐ[L] LaurentSeries L)
    (ha : traceAffineValuations F R) (x y u v : U)
    (reg : ∀ p, (0 ≤ (F p x).order ∧ 0 ≤ (F p y).order) ∨
      (0 ≤ (F p u).order ∧ 0 ≤ (F p v).order)) :
    ∃ d e : R, d+e = 1 ∧ (d:U)*x ∈ R ∧ (d:U)*y ∈ R ∧ (e:U)*u ∈ R ∧ (e:U)*v ∈ R := by
  let I := traceDenominatorIdeal R x ⊓ traceDenominatorIdeal R y
  let J := traceDenominatorIdeal R u ⊓ traceDenominatorIdeal R v
  have top : I ⊔ J = ⊤ := by
    by_contra hn
    obtain ⟨m,hm,sub⟩ := Ideal.exists_le_maximal _ hn
    obtain ⟨p,hr,ho,hv⟩ := ha m hm
    rcases reg p with h|h
    · exact transport_pair_outside R m hm (F p) hr ho hv x y h (le_sup_left.trans sub)
    · exact transport_pair_outside R m hm (F p) hr ho hv u v h (le_sup_right.trans sub)
  obtain ⟨d,hd,e,he,hde⟩ := Submodule.mem_sup.mp
    (show (1:R) ∈ I ⊔ J from by rw [top]; exact Submodule.mem_top)
  exact ⟨d,e,hde,hd.1,hd.2,he.1,he.2⟩

end Q484.Crystal

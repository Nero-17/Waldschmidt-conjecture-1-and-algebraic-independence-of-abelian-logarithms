import Q484.CrystalFull.TransportGraphCover

namespace Q484.Crystal
variable {L U : Type*} [Field L] [Field U] [Algebra L U]
set_option maxHeartbeats 1600000

theorem transport_nonzero_pair (R : Subalgebra L U) [IsFractionRing R U] (x y : U) :
    ∃ a : R, a ≠ 0 ∧ a ∈ traceDenominatorIdeal R x ⊓ traceDenominatorIdeal R y := by
  have aux (w : U) : ∃ d : R, d ≠ 0 ∧ d ∈ traceDenominatorIdeal R w := by
    obtain ⟨a,b,hb,h⟩ := IsFractionRing.div_surjective R w
    have n := nonZeroDivisors.ne_zero hb
    have nz : (b:U) ≠ 0 := fun z => n (Subtype.ext z)
    refine ⟨b,n,?_⟩
    change (b:U)*w ∈ R
    change (a:U)/(b:U) = w at h
    rw [← h,mul_div_cancel₀ _ nz]
    exact a.property
  obtain ⟨a,na,ha⟩ := aux x
  obtain ⟨b,nb,hb⟩ := aux y
  exact ⟨a*b,mul_ne_zero na nb,Ideal.mul_mem_right b _ ha,Ideal.mul_mem_left _ a hb⟩

theorem transport_shift_complement {P : Type*} (R : Subalgebra L U) [IsFractionRing R U]
    (F : P → U →ₐ[L] LaurentSeries L) (ha : traceAffineValuations F R) (x y u v : U)
    (t : R)
    (reg : ∀ p, (0 ≤ (F p x).order ∧ 0 ≤ (F p y).order) ∨
      ((F p (t:U)).coeff 0 ≠ 0 ∧ 0 ≤ (F p u).order ∧ 0 ≤ (F p v).order)) :
    ∃ d e : R, d ≠ 0 ∧ e ≠ 0 ∧ IsCoprime d (t*e) ∧
      (d:U)*x ∈ R ∧ (d:U)*y ∈ R ∧ (e:U)*u ∈ R ∧ (e:U)*v ∈ R := by
  let I := traceDenominatorIdeal R x ⊓ traceDenominatorIdeal R y
  let J := traceDenominatorIdeal R u ⊓ traceDenominatorIdeal R v
  have top : I ⊔ (Ideal.span {t} * J) = ⊤ := by
    by_contra hn
    obtain ⟨m,hm,sub⟩ := Ideal.exists_le_maximal _ hn
    obtain ⟨p,hr,ho,hv⟩ := ha m hm
    rcases reg p with h|⟨ht,h⟩
    · exact transport_pair_outside R m hm (F p) hr ho hv x y h (le_sup_left.trans sub)
    · apply transport_pair_outside R m hm (F p) hr ho hv u v h
      intro a ha'
      have te : t*a ∈ m := (show Ideal.span {t} * J ≤ m from le_sup_right.trans sub) (Ideal.mul_mem_mul
        (Ideal.subset_span (Set.mem_singleton t)) ha')
      exact (hm.isPrime.mem_or_mem te).resolve_left (fun e => ht ((hr t).mp e))
  obtain ⟨d,hd,b,hb,hdb⟩ := Submodule.mem_sup.mp
    (show (1:R) ∈ I ⊔ Ideal.span {t} * J from by rw [top]; exact Submodule.mem_top)
  obtain ⟨e,he,rfl⟩ := Ideal.mem_span_singleton_mul.mp hb
  by_cases nd : d = 0
  · rw [nd,zero_add] at hdb
    obtain ⟨a,na,h⟩ := transport_nonzero_pair R x y
    exact ⟨a,e,na,fun h => by simp [h] at hdb,⟨0,1,by simp [hdb]⟩,h.1,h.2,he.1,he.2⟩
  by_cases ne : e = 0
  · rw [ne,mul_zero,add_zero] at hdb
    obtain ⟨a,na,h⟩ := transport_nonzero_pair R u v
    exact ⟨d,a,nd,na,⟨1,0,by simp [hdb]⟩,hd.1,hd.2,h.1,h.2⟩
  exact ⟨d,e,nd,ne,⟨1,1,by simpa only [one_mul] using hdb⟩,hd.1,hd.2,he.1,he.2⟩

end Q484.Crystal



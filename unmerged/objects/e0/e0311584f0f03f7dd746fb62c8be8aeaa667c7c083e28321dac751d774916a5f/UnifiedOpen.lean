import Q484.Signed.SelmerContinuousInputs
import Mathlib.Topology.Algebra.Ring.Compact
import Mathlib.RingTheory.PowerSeries.Ideal
namespace Q484.Signed
open PowerSeries IsLocalRing
open scoped PowerSeries.WithPiTopology
set_option maxHeartbeats 1800000
theorem unified_open {p : ℕ} [Fact p.Prime] (I : Ideal (PowerSeries ℤ_[p]))
    (m n : ℕ) (hp : (p : PowerSeries ℤ_[p]) ^ m ∈ I)
    (hg : (X + 1 : PowerSeries ℤ_[p]) ^ (p ^ n) - 1 ∈ I) :
    IsOpen (X := PowerSeries ℤ_[p]) I := by
  letI : CompactSpace (PowerSeries ℤ_[p]) := by
    change CompactSpace ((Unit →₀ ℕ) → ℤ_[p])
    infer_instance
  have le : maximalIdeal (PowerSeries ℤ_[p]) ≤ I.radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf ?_
    rintro J ⟨ij,hj⟩
    letI := hj
    have pj : (p : PowerSeries ℤ_[p]) ∈ J := hj.mem_of_pow_mem m (ij hp)
    letI : CharP (PowerSeries ℤ_[p] ⧸ J) p :=
      (CharP.charP_iff_prime_eq_zero (Fact.out : Nat.Prime p)).2 (by
        simpa using (Ideal.Quotient.eq_zero_iff_mem.mpr pj))
    have xj : (X : PowerSeries ℤ_[p]) ∈ J := by
      have h := Ideal.Quotient.eq_zero_iff_mem.mpr (ij hg)
      rw [map_sub,map_pow,map_add,map_one,add_pow_char_pow,one_pow,add_sub_cancel_right] at h
      exact Ideal.Quotient.eq_zero_iff_mem.mp (eq_zero_of_pow_eq_zero h)
    intro r hr
    have h : constantCoeff r ∈ maximalIdeal ℤ_[p] := by
      rw [mem_maximalIdeal,mem_nonunits_iff]
      exact fun hu => hr (isUnit_iff_constantCoeff.mpr hu)
    rw [PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton] at h
    obtain ⟨z,hz⟩ := h
    have hc : C (constantCoeff r) ∈ J := by
      rw [hz,map_mul,map_natCast]
      exact J.mul_mem_right _ pj
    obtain ⟨v,hv⟩ := X_dvd_iff.mpr (show constantCoeff (r - C (constantCoeff r)) = 0 by simp)
    exact (J.sub_mem_iff_left hc).mp (hv.symm ▸ J.mul_mem_right v xj)
  obtain ⟨k,hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg le (IsNoetherian.noetherian _)
  exact AddSubgroup.isOpen_mono (H₁ := (maximalIdeal (PowerSeries ℤ_[p]) ^ k).toAddSubgroup)
    (H₂ := I.toAddSubgroup) hk (IsLocalRing.isOpen_maximalIdeal_pow _ _)
#print axioms unified_open
theorem unified_evaluation {p : ℕ} [Fact p.Prime]
    {J Y : Type*} [AddCommGroup J] [Module (PowerSeries ℤ_[p]) J]
    [AddCommGroup Y] [TopologicalSpace Y] (f : J →+ Y) (m n : ℕ)
    (hp : ∀ z, p ^ m • f z = 0)
    (hg : ∀ z, f (((X + 1 : PowerSeries ℤ_[p]) ^ (p ^ n)) • z) = f z) (z : J) :
    Continuous (fun r : PowerSeries ℤ_[p] => f (r • z)) := by
  let I : Ideal (PowerSeries ℤ_[p]) :=
    { carrier := {r | ∀ w : J, f (r • w) = 0}
      zero_mem' := by intro w; simp
      add_mem' := by
        intro a b ha hb w
        rw [add_smul,map_add,ha w,hb w,zero_add]
      smul_mem' := by
        intro a b hb w
        rw [smul_eq_mul,mul_comm,mul_smul]
        exact hb _ }
  have ho : IsOpen (X := PowerSeries ℤ_[p]) I := by
    apply unified_open I m n
    · intro w
      rw [← Nat.cast_pow,Nat.cast_smul_eq_nsmul,map_nsmul]
      exact hp w
    · intro w
      rw [sub_smul,one_smul,map_sub,hg,sub_self]
  rw [continuous_iff_continuousAt]
  intro x
  apply ContinuousAt.congr (continuousAt_const (y := f (x • z)))
  have ev := (continuousAt_id.sub (continuousAt_const (y := x))).eventually
    (ho.eventually_mem (show x - x ∈ I by simp))
  filter_upwards [ev] with a ha
  have eq : f ((a - x) • z) = 0 := ha z
  rw [sub_smul,map_sub,sub_eq_zero] at eq
  exact eq.symm
#print axioms unified_evaluation
local instance : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩

theorem unified_tate {p : ℕ} [Fact p.Prime] {J H : Type*} [AddCommGroup J]
    [Module (PowerSeries ℤ_[p]) J] [AddCommGroup H]
    (t : J →+ H →+ AddCircle (1 : ℚ))
    (ht : ∀ b : H, ∃ m : ℕ, p ^ m • b = 0)
    (hg : ∀ b : H, ∃ n : ℕ, ∀ z : J,
      t (((X + 1 : PowerSeries ℤ_[p]) ^ (p ^ n)) • z) b = t z b) :
    continuousTateAction p t := by
  intro z b
  obtain ⟨m,hm⟩ := ht b
  obtain ⟨n,hn⟩ := hg b
  let f : J →+ AddCircle (1 : ℚ) :=
    { toFun := fun v => t v b
      map_zero' := by simp
      map_add' := by intros; simp }
  refine unified_evaluation f m n ?_ hn z
  intro v
  change p ^ m • t v b = 0
  rw [← map_nsmul,hm,map_zero]
#print axioms unified_tate

theorem unified_dual {p : ℕ} [Fact p.Prime] {T : Type*} [AddCommGroup T]
    (B : AddSubgroup T) [Module (PowerSeries ℤ_[p]) (KummerChar B)] (e : T ≃+ T)
    (σ : B ≃+ B) (hs : ∀ x : B, (σ x).val = e x.val)
    (ht : ∀ b : B, ∃ m : ℕ, p ^ m • b = 0)
    (hg : ∀ b : B, ∃ n : ℕ, (σ : B → B)^[p ^ n] b = b)
    (pair : ∀ (χ : KummerChar B) (x : B),
      ((X : PowerSeries ℤ_[p]) • χ) (σ x) + χ (σ x) = χ x) :
    continuousDualAction p B e := by
  constructor
  · intro χ b
    obtain ⟨m,hm⟩ := ht b
    obtain ⟨n,hn⟩ := hg b
    let f : KummerChar B →+ AddCircle (1 : ℚ) :=
      { toFun := fun v => v b
        map_zero' := rfl
        map_add' := by intros; rfl }
    refine unified_evaluation f m n ?_ ?_ χ
    · intro v
      change p ^ m • v b = 0
      rw [← map_nsmul,hm,map_zero]
    · intro v
      have h (k : ℕ) : (((X + 1 : PowerSeries ℤ_[p]) ^ k) • v)
          ((σ : B → B)^[k] b) = v b := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ',mul_smul,add_smul,one_smul,Function.iterate_succ_apply']
          exact (pair _ _).trans ih
      have hh := h (p ^ n)
      rw [hn] at hh
      exact hh
  · intro χ x y hy
    have h : y = σ x := Subtype.ext (hy.trans (hs x).symm)
    rw [h]
    exact pair χ x
#print axioms unified_dual
end Q484.Signed


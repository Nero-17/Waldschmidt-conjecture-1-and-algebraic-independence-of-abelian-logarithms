import JActualMilneIntegerFlux
namespace Q484.Spectral
open Real Filter Topology Q484.Tensor MeasureTheory
open scoped Classical
set_option maxHeartbeats 1600000

theorem milneApproxNonzero {I : Type} {Y V B E : I → ℂ} {b : ℕ}
    (hY : Y ≠ 0) (hsign : ∀ w, Y w = 0 ∨ Y w = 1 ∨ Y w = -1)
    (hsum : ∀ w, Y w = V w + B w + E w)
    (hB : ∀ w, ∃ p : ℤ, B w = (2:ℂ)^b * (p:ℂ))
    (hb : 0 < b) (hE : ∀ w, ‖E w‖ < 1) : V ≠ 0 := by
  intro hV
  apply hY
  funext w
  change Y w = 0
  obtain ⟨p,hp⟩ := hB w
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  let q : ℤ := 2 ^ n * p
  have hBw : B w = ((2 * q : ℤ) : ℂ) := by
    rw [hp,hn,pow_succ]
    simp only [q,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
    ring
  have heq : Y w = ((2 * q : ℤ) : ℂ) + E w := by
    simpa only [hV,Pi.zero_apply,zero_add,hBw] using hsum w
  have hsmall : ∀ a : ℤ, E w = (a : ℂ) → a = 0 := by
    intro a ha
    have h := hE w
    rw [ha,← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs] at h
    have h' : |a| < (1 : ℤ) := by exact_mod_cast h
    obtain ⟨hl,hu⟩ := abs_lt.mp h'
    omega
  rcases hsign w with hz | hp' | hn'
  · exact hz
  · have ha : E w = ((1 - 2 * q : ℤ) : ℂ) := by
      rw [Int.cast_sub,Int.cast_one]
      exact eq_sub_of_add_eq' (heq.symm.trans hp')
    have := hsmall _ ha
    omega
  · have ha : E w = ((-1 - 2 * q : ℤ) : ℂ) := by
      rw [Int.cast_sub,Int.cast_neg,Int.cast_one]
      exact eq_sub_of_add_eq' (heq.symm.trans hn')
    have := hsmall _ ha
    omega

def milneNetworkSample (S W : Finset (ℝ × ℝ)) (N h : ℕ)
    (rate M C flux : ℝ) : Prop :=
  ∃ (I : Type) (_fi : Fintype I) (site : I → ↥S)
    (D : I → Type) (_fd : ∀ j, Fintype (D j))
    (A : Bool × ℝ → Type) (_fa : ∀ d, Fintype (A d)) (leg : ∀ d, A d → I),
    (∀ j, 0 < Fintype.card (D j)) ∧
    (∑ j, log (Fintype.card (D j)) / log 2) ≤ C * N ∧
    (∀ d, Function.Injective (leg d)) ∧
    (∀ d e, (∀ v ∈ W, direction d v ≠ 0) → (∀ v ∈ W, direction e v ≠ 0) →
      (∀ v ∈ W, direction d v < 0 ↔ direction e v < 0) →
      Set.range (leg d) = Set.range (leg e)) ∧
    0 ≤ M ∧
    (∃ Y V : (∀ j, D j) → ℂ, Y ≠ 0 ∧
      (∀ w, Y w = 0 ∨ Y w = 1 ∨ Y w = -1) ∧
      (∀ d, (∀ v ∈ W, direction d v ≠ 0) →
        Function.Bijective (fun w : {w // Y w ≠ 0} => fun a : A d => w.val (leg d a))) ∧
      (∃ B E : (∀ j, D j) → ℂ,
        (∀ w, Y w = V w + B w + E w) ∧
        (∀ w, ∃ p : ℤ, B w = (2:ℂ)^⌈rate * N⌉₊ * (p:ℂ)) ∧
        (∀ w, ‖E w‖ ≤ (2:ℝ)^(-(rate*N))) ∧
        (∀ w, ∃ a : ℤ, (2:ℂ)^h * E w = (a:ℂ))) ∧
      ∀ T ∈ n6CompleteTargets, ∀ q : ↥S → T.Y,
        (∀ a b, T.dist (q a) (q b) ≤ cartesianLength a.val b.val) →
        T.cost I (q ∘ site) D V ≤ M) ∧
    flux = ∫ d, ∑ a : A d, direction d (site (leg d a)).val *
      (log (Fintype.card (D (leg d a))) / log 2) ∂directionMeasure

theorem milneSampleFromNetwork {S W : Finset (ℝ × ℝ)} {N h : ℕ}
    {rate M C flux : ℝ} (hp : 0 < rate * N)
    (sample : milneNetworkSample S W N h rate M C flux) :
    boundary25Sample S W N h rate M C flux := by
  obtain ⟨I,fi,site,D,fd,A,fa,leg,pos,bits,inj,chamber,hM,
    ⟨Y,V,hy,sign,bij,⟨B,E,heq,hB,hE,hden⟩,cost⟩,hf⟩ := sample
  have hv := milneApproxNonzero hy sign heq hB (Nat.ceil_pos.mpr hp)
    (fun w => (hE w).trans_lt (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hp)))
  exact ⟨I,fi,site,D,fd,A,fa,leg,pos,bits,inj,chamber,hM,
    ⟨Y,V,hy,hv,sign,bij,⟨B,E,heq,hB,hE,hden⟩,cost⟩,hf⟩

end Q484.Spectral

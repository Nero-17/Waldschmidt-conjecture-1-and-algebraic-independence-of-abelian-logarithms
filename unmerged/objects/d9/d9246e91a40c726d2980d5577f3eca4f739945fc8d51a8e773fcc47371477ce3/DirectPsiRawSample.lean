import Q484.HeightFull.OrbitShiftSelect
import Q484.HeightFull.ChosenSampleFee
namespace Q484.Signed.Direct
open Q484.Crystal Q484.Height Q484.HeightGrid Q484.Local Finset NumberField
open scoped Classical NumberField
set_option maxHeartbeats 2100000
variable {I F : Type} [LinearOrder I] [Fintype I] [Field F] [NumberField F] {N d : ℕ} [NeZero N]
    (e : Fin d ≃ Col I (PairIndex I))
local notation "Rows" => (Fin d → ZMod N)
local notation "J" => (I ⊕ (Bool × Fin 2))
local notation "A" => (ZMod N × ZMod N)

theorem psiRawSample (R W H : ℝ) (hr : 2 ≤ R) (hw : 1 ≤ W)
    (hf : ballThreshold F / Real.log 2 ≤ W) (hH : 0 ≤ H) (hh : H ≤ W * Real.log 2)
    (recv : Finset (FinitePlace F))
    (c q : ℕ) (hq : 0 < q) (hc : c ≤ ⌈R^31⌉₊^2) (hj : Fintype.card J ≤ c)
    (hi : 3 * ((⌈R^31⌉₊^2).choose 2 * Fintype.card J) < N^2)
    (hp : 3 * (⌈R^31⌉₊^2*⌈R^31⌉₊^2) < Fintype.card (J → A))
    (ht : 3 * (((recv.card + Fintype.card (InfinitePlace F)) * Fintype.card Rows) * (⌈R^31⌉₊^2).choose c) < q^c)
    (bad : FinitePlace F → Finset Rows) (arch : InfinitePlace F → Finset Rows)
    (ha : ∀ w x, (univ.filter fun a : J → A => x + orbitShiftRow e a ∈ arch w).card * q ≤
      Fintype.card (J → A))
    (hb : ∀ w ∈ recv, ∀ x, (univ.filter fun a : J → A => x + orbitShiftRow e a ∈ bad w).card * q ≤
      Fintype.card (J → A))
    (loci : FinitePlace F → Rows → J → Finset A)
    (hl : ∀ l ∉ recv, ∀ x, (∑ j, (loci l x j).card) ≤ c)
    (ho : ∀ l ∉ recv, ∀ x y, y (e.symm .scalar) = 0 → (∀ j, y (e.symm (.center j)) = 0) →
      x+y ∈ bad l → ∃ j, orbitShiftPair e j (x+y) ∈ loci l x j) :
    ∃ (sample : Finset Rows) (B : ℕ),
      sample.card = ⌈R^31⌉₊^2 ∧ sample.Nonempty ∧ ⌈R^31⌉₊^2 ≤ sample.card ∧
      R^31 ≤ (⌈R^31⌉₊ : ℝ) ∧
      (∀ l x, (sample.filter fun y => x+y ∈ bad l).card ≤ c) ∧
      (∀ l x, (sample.filter fun y => x+y ∈ arch l).card ≤ c) ∧
      0 ≤ H ∧ ballThreshold F + sample.card * H ≤ B * Real.log 2 ∧
      (sample.card : ℝ) ≤ R^64 ∧ (B : ℝ) ≤ W * R^66 ∧
      (∀ j, Set.InjOn (orbitShiftPair (N:=N) e j) ↑sample) ∧
      (∀ side j, Set.InjOn (purePair (N:=N) e side j) ↑sample) ∧
      (∀ x ∈ sample, x (e.symm .scalar) = 0 ∧ ∀ j, x (e.symm (.center j)) = 0) := by
  have hr' : 0 < R := by linarith
  letI : NeZero (⌈R^31⌉₊^2) := ⟨by positivity⟩
  obtain ⟨s,hs,hcard,hinj,hpure,hz,harch,hbad⟩ :=
    orbitShiftJoint e recv (t:=⌈R^31⌉₊^2) c q hq hc hj hi hp ht bad arch ha hb loci hl ho
  obtain ⟨hp',hsz,B,hb',hB⟩ := chosen_sample_fee s R W H hr hw hcard hf hh
  exact ⟨s,B,hcard,hs,hcard.ge,hp',hbad,harch,hH,hb',hsz,hB,hinj,hpure,hz⟩

#print axioms psiRawSample
end Q484.Signed.Direct

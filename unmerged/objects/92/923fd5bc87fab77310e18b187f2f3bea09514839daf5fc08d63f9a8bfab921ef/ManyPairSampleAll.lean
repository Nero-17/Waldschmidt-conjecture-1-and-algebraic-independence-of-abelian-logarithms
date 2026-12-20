import Q484.SingleCrystal.ChainShiftJetGeometry
namespace Q484.JointCrystal
open Q484.Local Q484.MovingCompare Q484.AddChange Q484.PositiveSection NumberField Finset
open scoped Classical NumberField
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable def manyPairSampleAll {F V : Type} [Field F] [NumberField F]
    {m n d c : ℕ} [NeZero (m^(2*n))] {R A B H : ℝ}
    (x : (Fin d → ZMod (m^(2*n))) → V → F) (fw : complexBallApproximation F)
    (hc : c ≤ ⌈R^31⌉₊^2) (hcg : d ≤ c)
    (hp : 3 * ((⌈R^31⌉₊^2) * (⌈R^31⌉₊^2)) < Fintype.card (Fin d → ZMod (m^(2*n))))
    (row : ∀ y, jointEnvelope (fun z => ∃ i, x y i = z) H)
    (archBound : ∀ (v : InfinitePlace F) y, ∀ i, ‖v.embedding (x y i)‖ ≤ Real.exp A)
    (b : FinitePlace F → ℝ) (hb : ∀ v, 0 ≤ b v)
    (cost : ∀ s, coefficientCost s b (fun _ => 0) ≤ B)
    (bound : ∀ v : FinitePlace F, ∀ y i, v (x y i) ≤ Real.exp (b v))
    (hc₀ : 0 < c) : ChainShiftJetGeometry c R A B H x := by
  let P := Fin (⌈R^31⌉₊^2)
  letI : NeZero (⌈R^31⌉₊^2) := ⟨(hc₀.trans_le hc).ne'⟩
  have hn : 0 < m^n := by
    have h := NeZero.pos (m^(2*n))
    rw [Nat.mul_comm, pow_mul] at h
    exact Nat.pos_of_ne_zero fun he => by simp [he] at h
  let T := 3 * ((Fintype.card (InfinitePlace F) * Fintype.card (Fin d → ZMod (m^(2*n)))) *
      (⌈R^31⌉₊^2).choose c)
  have ht : T < (T+1)^c := (Nat.lt_succ_self T).trans_le (Nat.le_self_pow hc₀.ne' _)
  refine {
    J := Fin d, A := ZMod (m^(2*n)), P := P, fw := fw, hsz := Fintype.card_fin _,
    N := m^n, g := 1, C := 0, hN := hn, hg := by decide, hA := ?_,
    embed := Function.Embedding.refl _, loci := fun _ _ => ∅, hbad := ?_,
    recv := ∅, q := T+1, hq := Nat.succ_pos _, hc := by simpa [P] using hc,
    hcg := by simpa using hcg, hi := ?_, hp := by simpa [P] using hp, ht := by simpa [P,T] using ht,
    accept := fun _ _ => True, arch := fun _ _ => True, good := fun _ _ _ => True,
    ha := ?_, hw := ?_, other := ?_, row := row, archBound := fun v y _ => archBound v y, finBound := ?_ }
  · rw [ZMod.card, Nat.mul_comm 2 n, pow_mul]
  · intros
    simp
  · simpa using (pow_pos hn 2)
  · intros
    simp
  · intros
    simp
  · intro incidence f hf hinj
    exact ⟨fun _ _ _ => trivial,fun _ _ _ => by simp⟩
  · intro incidence f hf hinj
    exact ⟨b,hb,cost,fun v y _ => bound v y⟩
#print axioms manyPairSampleAll
end Q484.JointCrystal

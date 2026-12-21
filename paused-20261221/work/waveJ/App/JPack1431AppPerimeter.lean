import JActualAppNextAlphabet
namespace Q484.Perimeter.Scalar
open Q484.Spectral (cartesianLength)
open Q484.Tensor (δ)
open scoped Classical
noncomputable section

theorem sum_supported_alphabets1431 {Δ : Set (ℝ × ℝ) → ℝ}
    (G : WholePlane ℚ Δ) (bits : G.bits)
    (pos : ∀ t : Set (ℝ × ℝ), t.Finite → t.Nontrivial → 0 < Δ t)
    (pair : ∀ a b, Δ {a,b} = cartesianLength a b)
    (S : Type) [Fintype S] [DecidableEq S] (p : S → ℝ × ℝ)
    (hp : Function.Injective p) (ap : 0 < Δ (Set.range p))
    {J : Type} [Fintype J] (I : J → Set S) (hi : ∀ j, (I j).Nonempty)
    (D : J → Type) [∀ j, Fintype (D j)] [∀ j, Nonempty (D j)] :
    Δ (Set.range p) * (∑ j, Real.log ((G.atSites S p hp ap).value
      (fun i => i ∈ I j → D j) (fullDiagonal (I j) (D j))) / Real.log 2) =
      ∑ j, δ (p '' I j) * (Real.log (Fintype.card (D j)) / Real.log 2) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ =>
    rational_supported_alphabet_U30 G bits pos pair S p hp ap (I j) (hi j) (D j)

theorem finite_port_witness1431 {Δ : Set (ℝ × ℝ) → ℝ}
    (G : WholePlane ℚ Δ) (bits : G.bits)
    (pos : ∀ t : Set (ℝ × ℝ), t.Finite → t.Nontrivial → 0 < Δ t)
    (pair : ∀ a b, Δ {a,b} = cartesianLength a b)
    {S : Type} [Fintype S] (p : S → ℝ × ℝ) (hp : Function.Injective p)
    (I : Set S) (hI : I.Nontrivial) :
    0 < δ (p '' I) ∧ ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧
      δ {p i, p j} = cartesianLength (p i) (p j) ∧ 0 < cartesianLength (p i) (p j) := by
  have ht : (p '' I).Finite := (Set.toFinite I).image p
  have hn : (p '' I).Nontrivial := by
    obtain ⟨i, hi, j, hj, hij⟩ := hI
    exact ⟨p i, ⟨i, hi, rfl⟩, p j, ⟨j, hj, rfl⟩, fun h => hij (hp h)⟩
  obtain ⟨hpos, a, ha, b, hb, hab, heq, hlen⟩ :=
    finite_pair_witness_U30 G bits pos pair (p '' I) ht hn
  obtain ⟨i, hi, rfl⟩ := ha
  obtain ⟨j, hj, rfl⟩ := hb
  exact ⟨hpos, i, hi, j, hj, fun h => hab (congrArg p h), heq, hlen⟩

end
end Q484.Perimeter.Scalar

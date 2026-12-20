import Q484.SignedFull.DirectSampledClear
import Q484.SignedFull.DirectSampledDegree
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.MovingCompare Q484.Crystal Q484.Criterion Q484.Readout Q484.Tensor MvPolynomial NumberField
open Q484.Smooth Q484.Spectral
open scoped Classical
set_option maxHeartbeats 2000000

theorem sampled_grid_inputs {I J X F S K : Type} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    [Fintype X] [DecidableEq X] [NormedField K] [IsUltrametricDist K]
    (σ : F →+* K) (x : MarkParam I J → K)
    (letters : S → Matrix X X (MvPolynomial (MarkParam I J) F)) (raw : S → Matrix X X F)
    {m s : ℕ} (digits : Fin (m*s) × Bool → ℤ → List S)
    (u : Fin (m*s) × Bool → ℕ → ℤ) (w : Fin (m*s) × Bool → ℕ → F)
    (c : Fin (m*s) × Bool → Matrix X X F) (T : Finset ℕ)
    {p d a dw dc dop : ℕ} {B D δ : ℝ} (hB : 0 ≤ B) (hd : 0 ≤ δ)
    (hw : ∀ t j, j ∈ T → ‖σ (w t j)‖ ≤ B)
    (hc : ∀ t i j, ‖σ (c t i j)‖ ≤ B * D^(p+1))
    (hD : 1 ≤ D) (hl : ∀ t z, (digits t z).length ≤ p)
    (hop : ∀ z i j, localPair D δ (σ (raw z i j)) (eval x (MvPolynomial.map σ (letters z i j))))
    (hdeg : ∀ z i j, (letters z i j).totalDegree ≤ d)
    (hletters : ∀ z i j, clearsGrid a (letters z i j))
    (hwc : ∀ t j, j ∈ T → ∃ z : 𝓞 F, (dw : F) * w t j = algebraMap (𝓞 F) F z)
    (hcc : ∀ t i j, ∃ z : 𝓞 F, (dc : F) * c t i j = algebraMap (𝓞 F) F z)
    (hwop : dw*a^p ∣ dop) (hdc : dc ∣ dop) :
    let poly : Fin (m*s) × Bool → Matrix X X (MvPolynomial (MarkParam I J) F) := fun t => (∑ j ∈ T, (C (w t j) : MvPolynomial (MarkParam I J) F) •
      sampledOps letters digits u t j) + (c t).map C
    let ops : Fin (m*s) × Bool → Matrix X X F := fun t => (∑ j ∈ T, w t j • ((digits t (u t j)).map raw).prod) + c t
    ∀ t i j, (poly t i j).totalDegree ≤ p*d ∧ clearsGrid dop (poly t i j) ∧
      localPair (B*D^(p+1)) (B*(δ*D^p)) (σ (ops t i j))
        (eval x (MvPolynomial.map σ (poly t i j))) := by
  intro poly ops t i j
  refine ⟨sampled_degree letters (fun t a => digits t (u t a)) w c T
    (fun t a _ => hl t (u t a)) hdeg t i j,
    sampled_clear letters digits u w c T hletters hwc hcc hl hwop hdc t i j, ?_⟩
  have h := sampled_ops_pair σ x letters raw digits u w c T hB hd hw hc hD hl hop t i j
  simp only [weighted_entries letters] at h
  exact h

#print axioms sampled_grid_inputs
end Q484.Signed.Direct

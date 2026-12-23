import U29ConjugateGaussianDigits
import U29AssignedSumConjugate

namespace Q484.Unnumbered20
open Q484.Tensor Q484.Spectral Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

def encodedFamily29 {T I H : Type} [Fintype T]
    [Fintype I] [Fintype H] [DecidableEq I] [DecidableEq H]
    {A ρ s d t : ℕ} (c : T → T) (digits k : ℕ)
    (blocks : T → ℕ → Fin 2 → Fin A → Matrix H H ℂ)
    (P : T → ℕ → Fin 2 → Matrix (Fin A × (I × H)) (Fin ρ) ℂ)
    (Q : T → ℕ → Fin 2 → Matrix (Fin ρ) (Fin A × (I × H)) ℂ)
    (left : T → Matrix (EndIndex s d) (Fin A × (I × H)) ℂ)
    (right : T → Matrix (Fin A × (I × H)) (EndIndex s d) ℂ)
    (weight : T → ℂ)
    : Prop :=
      ∃ enc : ℂ → GaussianInt[X],
        enc 0 = 0 ∧
        (∀ z n, (enc (star z)).coeff n = star ((enc z).coeff n)) ∧
        (∀ (x : ℝ) n, ((enc (x : ℂ)).coeff n).im = 0) ∧
        (∀ z : ℂ, ‖z‖ ≤ 2^k →
          (enc z).natDegree ≤ digits+k+1 ∧
          gaussianMass (enc z) ≤ 2*((digits+k+1 : ℕ) : ℝ) ∧
          (∀ n, |((enc z).coeff n).re| ≤ 1 ∧ |((enc z).coeff n).im| ≤ 1) ∧
          ‖z - gaussianEval gaussianPlus digits 2 (enc z)‖ ≤ 1/2^digits) ∧
        (∀ z, weight z = 0 → enc (weight z) = 0) ∧
        let cb := fun z (i : Fin s) a j =>
          (blocks z i.val a j).map (fun w => enc w * X^digits)
        let cp := fun z (i : Fin s) a => (P z i.val a).map enc
        let cq := fun z (i : Fin s) a => (Q z i.val a).map enc
        let term := fun z => assignedChain (t:=t) (cb z) (cp z) (cq z)
          (enc (weight z)) ((left z).map enc) ((right z).map enc)
        let total := fun e : ChainEntries s d t => ∑ z : T, term z e
        (∀ z e n, (term (c z) e).coeff n = star ((term z e).coeff n)) ∧
        ∀ e n, ((total e).coeff n).im = 0 ∧
          ∀ shift : ℕ, gaussianRealCoeff shift (total e) ((n : ℤ) - shift) =
            ((total e).coeff n).re

theorem encodeFamily29 {T I H : Type} [Fintype T]
    [Fintype I] [Fintype H] [DecidableEq I] [DecidableEq H]
    {A ρ s d t : ℕ} (c : T → T) (digits k : ℕ)
    (blocks : T → ℕ → Fin 2 → Fin A → Matrix H H ℂ)
    (P : T → ℕ → Fin 2 → Matrix (Fin A × (I × H)) (Fin ρ) ℂ)
    (Q : T → ℕ → Fin 2 → Matrix (Fin ρ) (Fin A × (I × H)) ℂ)
    (left : T → Matrix (EndIndex s d) (Fin A × (I × H)) ℂ)
    (right : T → Matrix (Fin A × (I × H)) (EndIndex s d) ℂ)
    (weight : T → ℂ)
    (inv : Function.Involutive c)
    (hc : ∀ z i a j, blocks (c z) i a j = (blocks z i a j).map (starRingEnd ℂ))
    (hp : ∀ z i a, P (c z) i a = (P z i a).map (starRingEnd ℂ))
    (hq : ∀ z i a, Q (c z) i a = (Q z i a).map (starRingEnd ℂ))
    (hl : ∀ z, left (c z) = (left z).map (starRingEnd ℂ))
    (hr : ∀ z, right (c z) = (right z).map (starRingEnd ℂ))
    (hw : ∀ z, weight (c z) = star (weight z))
    : encodedFamily29 (s:=s) (d:=d) (t:=t) c digits k blocks P Q left right weight := by
  obtain ⟨enc, hz, hstar, hreal, hquality⟩ := u29ConjugateGaussianDigits digits k
  have hzero : ∀ z, weight z = 0 → enc (weight z) = 0 := by
    intro z h
    rw [h, hz]
  exact ⟨enc, hz, hstar, hreal, hquality, hzero,
    u29_assigned_sum_conjugate (s := s) (d := d) (t := t)
      c inv blocks P Q left right weight hc hp hq hl hr hw enc hstar digits⟩

end
end Q484.Unnumbered20

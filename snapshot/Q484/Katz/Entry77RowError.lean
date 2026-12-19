import Q484.Katz.Entry77RowCut
import Q484.Katz.Entry77LetterError
namespace Q484.Katz
open Q484.Tensor Q484.Quant MvPolynomial
set_option maxHeartbeats 1200000

theorem entry77RowError {F K L V W T : Type} [Field F] [NormedField K]
    [IsUltrametricDist K] [NormedField L] (σ : F →+* L) (lift : L →+* K)
    (iso : ∀ a, ‖lift a‖ = ‖a‖) (pt : V → L) (s : Finset T) (c : T → F)
    (words : T → List W) (a : W → F) (poly : W → MvPolynomial V F)
    (pureJet recvJet : W → K) (height P δ : ℝ)
    (unit : ∀ w, ‖pureJet w‖ ≤ 1)
    (hd : 0 ≤ δ) (small : δ ≤ 1) (price : (2:ℝ)^height * δ ≤ (2:ℝ)^(-40*P))
    (hc : ∀ t ∈ s, ‖lift (σ (c t))‖ ≤ (2:ℝ)^height)
    (ha : ∀ w, lift (σ (a w)) = pureJet w)
    (cut : ∀ w, ‖recvJet w - lift (eval pt (MvPolynomial.map σ (poly w)))‖ ≤ δ)
    (raw : F) (repl : MvPolynomial V F)
    (hr : raw = entry77Expand s c words a)
    (hp : repl = entry77Expand s (C ∘ c) words poly) :
    ‖σ raw‖ ≤ (2:ℝ)^height ∧
      (recvJet = pureJet → ‖σ raw - eval pt (MvPolynomial.map σ repl)‖ ≤ (2:ℝ)^(-40*P)) := by
  let φ := lift.comp σ
  let ψ := lift.comp ((eval pt).comp (MvPolynomial.map σ))
  have he : φ ∘ a = pureJet := funext ha
  have hψ : ψ ∘ C ∘ c = φ ∘ c := by
    funext t
    simp [φ, ψ]
  have h₀ : lift (σ raw) = jetLetter s (φ ∘ c) words pureJet := by
    rw [hr]
    exact (entry77Expand_map φ s c words a).trans (by rw [he])
  have h₁ : lift (eval pt (MvPolynomial.map σ repl)) = jetLetter s (φ ∘ c) words (ψ ∘ poly) := by
    rw [hp]
    exact (entry77Expand_map ψ s (C ∘ c) words poly).trans (by rw [hψ])
  have h := entry77LetterError (S := Unit) (X := Unit) (Ξ := Unit) (L := fun _ => L)
    (fun _ => σ) (fun _ => lift) (fun _ => iso) (fun _ => pt)
    (fun _ => Matrix.of fun _ _ => raw) (fun _ _ => Matrix.of fun _ _ => repl)
    s (fun _ _ _ _ => φ ∘ c) (fun _ _ _ _ => words) pureJet recvJet
    (fun _ => ψ ∘ poly) height P unit (fun _ _ _ _ => hc) (fun _ _ _ _ => h₀)
    δ hd price (fun _ => cut) small (fun _ _ _ _ => h₁)
  exact ⟨h.1 () () () (),fun r => (h.2 r () () () ()).2.2⟩
#print axioms entry77RowError
end Q484.Katz


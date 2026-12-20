import Q484.SignedFull.DirectFinalJetSignedPoint
import Q484.SignedFull.DirectFinalJetCanonical
namespace Q484.CrystalFull
open Q484.Mixed Q484.Smooth Q484.Arch MvPowerSeries Matrix Q484.Signed.Direct
open Q484.Crystal Q484.JointCrystal
variable {K Y : Type} [NormedField K] [DecidableEq Y] {n : ℕ}
variable {I J₀ C₀ : Type} [Fintype (Col I J₀)] [DecidableEq (Col I J₀)]
variable {ι F : Type} [Field F] [CharZero F] [CharZero K]
  [IsUltrametricDist K] [CompleteSpace K] [Fintype ι]
variable [Fintype I] [Fintype J₀] [Fintype C₀]
variable [DecidableEq C₀]
open Q484.Criterion Q484.Tensor Q484.Readout
set_option maxHeartbeats 2400000

theorem jetTransport_final_signed (φ : F →+* K) {ρ : ℝ} (hr : 0 < ρ)
    (Δ : Polynomial F) (hΔ : Δ.eval 0 ≠ 0) (r : JetBaseData (Fin n) F K φ Δ)
    {A p : ℝ} (ha : 1 ≤ A) (hp : 1 < p)
    (base : ∀ i, JetSeriesBound ρ A (r.w i)) (c : JetSeriesBound ρ A r.c) :
    ∃ E : ℕ, ∀ (Ω G : Type) [Field Ω] [CharZero Ω] [Algebra K Ω] [AddCommGroup G]
    (z : Y → ι × Fin 3 → PowerSeries K)
    (u : F) (_hu : ‖φ u‖ < ρ) (J H : ℕ) (f : MvPolynomial (ι × Fin 3) F)
    (a : Y → ι → JetFrameData (Fin n) K (φ u))
    (_q : ∀ y i, JetMarkedSection K Ω G (z y (i,0)) (z y (i,1)) (z y (i,2))
      (a y i).c.val r.B r.α r.β)
    (_hc : ∀ y i, (a y i).c.val = r.c)
    (_hl : ∀ y i, (a y i).L.map PowerSeries.derivative = !![r.α,r.β;-r.k,-r.α] * (a y i).L)
    (_zero : ∀ y ij, JetSeriesBound ρ A (z y ij))
    (_dirs : ∀ y i j k, JetSeriesBound ρ A
      (jetMovingColumn (a y i).L ((a y i).B *ᵥ (a y i).ξ j) k))
    (curve : I → C₀) (u₀ : C₀) (n₀ : ℕ) (row col : J₀ → I)
    (χ q₀ : I → MvPolynomial (FinalParam I J₀ C₀) F)
    (marks : MarkIndex I J₀ → K) (B : C₀ → Frame K)
    (N shift : ℕ) (node : ManyNode C₀ N) (fp fa : K) (hb : ∀ s, (B s).det = 1)
    (label : ι → I ⊕ Fin 2) (e : Fin n ≃ Col I J₀)
    (_hB : ∀ y i, (a y i).B = (fun s => (B s)⁻¹ * manyNodeMatrix K node s) ((label i).elim curve (fun _ => u₀)))
    (_hξ : ∀ y i j, (a y i).ξ j = finalSourceVector n₀ marks (label i) (e j))
    (c₀ : ι → F) (z₀ : Y → ι × Fin 3 → F)
    (hc₀ : ∀ y i, PowerSeries.constantCoeff (a y i).c.val = φ (c₀ i))
    (hz₀ : ∀ y i, PowerSeries.constantCoeff (z y i) = φ (z₀ y i))
    (W L P M : ℝ) (D : ℕ) (hw : p ≤ (2:ℝ)^W) (hW : 0 ≤ W)
    (hL : 0 < L) (hdec : ‖φ u‖ / ρ ≤ (2:ℝ)^(-L))
    (hm : jetGaussNorm φ f ≤ M) (hf : f.totalDegree ≤ D)
    (hH : ⌈(W*(E*(D+J+1) : ℕ) + (40*P + Real.logb 2 (max 1 M)))/L⌉₊ ≤ H)
    (i j : JetIndex n J × Y),
    let S := fun (y : Y) (t : ι × Fin 3) => jetAtPoint
      (fun b => ∑' k, PowerSeries.coeff k (z y (t.1,b)) * (φ u)^k)
      (jetAt (φ u) (a y t.1).c) (a y t.1).ξ t.2
    let source := fun y => MvPolynomial.aeval (S y) (MvPolynomial.map φ f)
    let target := centralTransport Δ r.field (MvPolynomial.rename Sum.inl f) u H
    ‖productJet J (fun y m => coeff (Finsupp.equivFunOnFinite.symm m) (source y)) i j -
     MvPolynomial.eval₂Hom φ (finalJetSignedPoint shift marks B node fp fa)
       (MvPolynomial.rename signedSlot (finalJetTranslate shift (productJet J (fun y m =>
        finalJetPolynomial curve u₀ n₀ row col χ q₀ label e c₀ (z₀ y) target m) i j)))‖ ≤
      (2:ℝ)^(-40*P) := by
  obtain ⟨E,hE⟩ := jetTransport_final_canonical (ι:=ι) (Y:=Y) (I:=I) (J₀:=J₀) (C₀:=C₀) φ hr Δ hΔ r ha hp base c
  refine ⟨E,?_⟩
  intro Ω G _ _ _ _ z u hu J H f a q hc hl zero dirs curve u₀ n₀ row col χ q₀ marks B N shift node fp fa hb label e hB hξ c₀ z₀ hc₀ hz₀ W L P M D hw hW hL hdec hm hf hH i j
  dsimp only
  rw [finalJetSigned_point_eval (L:=shift) φ marks B node fp fa hb]
  exact hE Ω G z u hu J H f a q hc hl zero dirs curve u₀ n₀ row col χ q₀ marks
    (fun s => (B s)⁻¹ * manyNodeMatrix K node s) label e hB hξ c₀ z₀ hc₀ hz₀ W L P M D hw hW hL hdec hm hf hH i j

#print axioms jetTransport_final_signed
end Q484.CrystalFull

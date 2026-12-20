import Q484.SignedFull.DirectFinalJetTransportPoly
import Q484.SignedFull.DirectFinalJetForty
namespace Q484.CrystalFull
open Q484.Mixed Q484.Smooth Q484.Arch MvPowerSeries Matrix Q484.Signed.Direct
open Q484.Crystal Q484.JointCrystal
variable {K Y : Type} [NormedField K] [DecidableEq Y] {n : ℕ}
variable {I J₀ C₀ : Type} [Fintype (Col I J₀)] [DecidableEq (Col I J₀)]
variable {ι F : Type} [Field F] [CharZero F] [CharZero K]
  [IsUltrametricDist K] [CompleteSpace K] [Fintype ι]
variable [Fintype I] [Fintype J₀] [Fintype C₀]
set_option maxHeartbeats 2400000

theorem jetTransport_final_budget (φ : F →+* K) {ρ : ℝ} (hr : 0 < ρ)
    (Δ : Polynomial F) (hΔ : Δ.eval 0 ≠ 0) (r : JetBaseData (Fin n) F K φ Δ)
    {A p : ℝ} (ha : 1 ≤ A) (hp : 1 < p)
    (base : ∀ i, JetSeriesBound ρ A (r.w i)) (c : JetSeriesBound ρ A r.c) :
    ∃ E : ℕ, ∀ (Ω G : Type) [Field Ω] [CharZero Ω] [Algebra K Ω] [AddCommGroup G]
    (z : Y → ι × Fin 3 → PowerSeries K)
    (u : F) (_hu : ‖φ u‖ < ρ) (J H : ℕ) (f : MvPolynomial (ι × Fin 3) F)
    (T S : Y → ι × Fin 3 → MvPowerSeries (Fin n) K)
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
    (marks : MarkIndex I J₀ → K) (B : C₀ → Matrix (Fin 2) (Fin 2) K)
    (label : ι → I ⊕ Fin 2) (e : Fin n ≃ Col I J₀)
    (_hB : ∀ y i, (a y i).B = B ((label i).elim curve (fun _ => u₀)))
    (_hξ : ∀ y i j, (a y i).ξ j = finalSourceVector n₀ marks (label i) (e j))
    (_ht : ∀ y i, jetInvariantAt (fun j => T y (i,j)) (PowerSeries.constantCoeff (a y i).c.val)
      (fun j b => MvPolynomial.eval₂Hom φ (manyEntries marks B)
        (finalJetMatrix F curve u₀ n₀ row col χ q₀ (finalEllipticRow (label i) b) (e j))))
    (_hs : ∀ y i, jetInvariantAt (fun j => S y (i,j)) (jetAt (φ u) (a y i).c) (a y i).ξ)
    (_t : ∀ y i, PowerSeries.constantCoeff (z y i) = constantCoeff (T y i))
    (_s : ∀ y i, (∑' k, PowerSeries.coeff k (z y i) * (φ u)^k) = constantCoeff (S y i))
    (c₀ : ι → F) (z₀ : Y → ι × Fin 3 → F)
    (hc₀ : ∀ y i, PowerSeries.constantCoeff (a y i).c.val = φ (c₀ i))
    (hz₀ : ∀ y i, PowerSeries.constantCoeff (z y i) = φ (z₀ y i))
    (W L P M : ℝ) (D : ℕ) (hw : p ≤ (2:ℝ)^W) (hW : 0 ≤ W)
    (hL : 0 < L) (hdec : ‖φ u‖ / ρ ≤ (2:ℝ)^(-L))
    (hm : jetGaussNorm φ f ≤ M) (hf : f.totalDegree ≤ D)
    (hH : ⌈(W*(E*(D+J+1) : ℕ) + (40*P + Real.logb 2 (max 1 M)))/L⌉₊ ≤ H)
    (i j : JetIndex n J × Y),
    let source := fun y => MvPolynomial.aeval (S y) (MvPolynomial.map φ f)
    let target := centralTransport Δ r.field (MvPolynomial.rename Sum.inl f) u H
    ‖productJet J (fun y m => coeff (Finsupp.equivFunOnFinite.symm m) (source y)) i j -
     MvPolynomial.eval₂Hom φ (manyEntries marks B) (productJet J (fun y m =>
        finalJetPolynomial curve u₀ n₀ row col χ q₀ label e c₀ (z₀ y) target m) i j)‖ ≤
      (2:ℝ)^(-40*P) := by
  obtain ⟨E,hE⟩ := jetTransport_final_polynomial (ι:=ι) (Y:=Y) (I:=I) (J₀:=J₀) (C₀:=C₀)
    φ hr Δ hΔ r ha hp base c
  refine ⟨E,?_⟩
  intro Ω G _ _ _ _ z u hu J H f T S a q hc hl zero dirs curve u₀ n₀ row col χ q₀ marks B label e
    hB hξ ht hs t s c₀ z₀ hc₀ hz₀ W L P M D hw hW hL hdec hm hf hH i j
  exact (hE Ω G z u hu J H f T S a q hc hl zero dirs curve u₀ n₀ row col χ q₀ marks B label e
    hB hξ ht hs t s c₀ z₀ hc₀ hz₀ i j).trans
    (jetTransport_final_forty (E:=E) (J:=J) (P:=P) φ f u hr (zero_le_one.trans hp.le)
      hw hW hL hdec hm hf hH)

#print axioms jetTransport_final_budget
end Q484.CrystalFull

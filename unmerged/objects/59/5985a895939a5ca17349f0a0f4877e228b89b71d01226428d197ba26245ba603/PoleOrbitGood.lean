import Q484.HeightComplex.PoleGridGood
import Q484.HeightComplex.BadOpen
import Q484.HeightFull.OrbitBaseJetGrid
namespace Q484.Height
open ComplexFactor Q484.Crystal MarkedProjection Q484.Mixed Q484.FourierCut
set_option maxHeartbeats 2200000
theorem hpPoleGood {I B : Type} {K : I → Type} [∀ i, Fintype (K i)]
    {G : Type*} [AddCommGroup B] [AddCommGroup G] {d : ℕ}
    (E₀ : EllipticChart K) (A : FrameForms K d) (periods : FW.Periods)
    (uniformMap : ℂ →+ G) (emb : B →+ G) (D : ∀ i, K i → B)
    (hD : ∀ i j, uniformMap (E₀.q i j) = emb (D i j))
    (kernel : ∀ z, uniformMap z = 0 → ∃ k, z = FW.period periods k)
    (p : Fin d → ℂ) (Q : I → B) (hq : ∀ i, uniformMap (A.z i p) = emb (Q i))
    (hn : ∀ i, ∀ a ∈ hpPoleMarks E₀ i, ∀ r, A.z i p - a ≠ FW.period periods r) :
    Good Q D := by
  intro i
  have avoid (a : ℂ) (ha : a ∈ hpPoleMarks E₀ i) : emb (Q i) ≠ uniformMap a := by
    intro he
    obtain ⟨r,hr⟩ := kernel (A.z i p-a) (by rw [map_sub,hq,he,sub_self])
    exact hn i a ha r hr
  refine ⟨fun he => avoid 0 (hpPoleOrigin E₀ i) (by rw [he,map_zero,map_zero]),?_⟩
  intro j
  exact ⟨fun he => avoid _ (hpPoleSigns E₀ i j).1 (by rw [he,hD]),
    fun he => avoid _ (hpPoleSigns E₀ i j).2 (by rw [he,map_neg,map_neg,hD])⟩
#print axioms hpPoleGood
theorem hpPoleOrbitGood {I : Type} [LinearOrder I] [Fintype I] {d N : ℕ} [NeZero N]
    (f : Col I (PairIndex I) ≃ Fin d)
    (Λ η : ℤ × ℤ →+ ℂ) (z t : I → ℂ) (γ : PairIndex I → ℂ)
    (P : FW.Periods) (period_eq : ∀ k, Λ k = FW.period P k)
    (E : EllipticChart (Labels (upperMarks (I := I))))
    {G H V : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup V]
    (u : ℂ →+ H) (emb : G →+ H) (exactness : ∀ w, u w = 0 ↔ ∃ a, Λ a = w)
    (D : ∀ i : I, upperMarks i → G)
    (hp : ∀ i j, u (E.q i j) = emb (marks D i j))
    (Q : V) (basis : killedBy N V ≃+ TorsionCoords I N)
    (β : killedBy N G ≃+ ZMod N × ZMod N) (base : V → I → G)
    (hq : ∀ y : Fin d → ZMod N, let w := y ∘ f
      let k := gridPeriodCount I (columnSplit I N w).1.1.val
      ∀ i, u (((k i : ℂ) * Sum.elim z (fun _ => 0) i + Λ (gridPeriodLift f y i)) / N) =
        emb (combined (base (orbitMarkedPoint Q basis w)) (orbitPurePoint β w) i)) :
    letI := modeLabelsFintype (I := I)
    let A := periodForms ((modeColumns I).trans f)
      (fullPeriods f (twistPeriods Λ η) (twistLiftColumns z t) γ) (columnFlip ∘ f.symm)
    ∀ x : Multiplicative (Fin d → ZMod N),
      (∀ i, ∀ a ∈ hpPoleMarks E i, ∀ r, A.z i (hpComplexCenter x) - a ≠ FW.period P r) →
      Good (combined (base (orbitMarkedPoint Q basis (x.toAdd ∘ f)))
        (orbitPurePoint β (x.toAdd ∘ f))) (marks D) := by
  letI := modeLabelsFintype (I := I)
  intro A x hn
  have h := hpPoleGridGood f Λ η z t γ P period_eq E u emb exactness (marks D) hp
    x.toAdd _ (hq x.toAdd) hn
  exact fun i => ⟨h.1 i,h.2 i⟩
#print axioms hpPoleOrbitGood
end Q484.Height


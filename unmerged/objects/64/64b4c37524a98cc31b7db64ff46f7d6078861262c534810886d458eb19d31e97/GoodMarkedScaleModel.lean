import Q484.HeightFull.OrbitShiftEventually
open Filter
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.Mixed
open Q484.CompareFull Q484.Arch Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
open Q484.ChartPhysical Q484.FourierCut

open Q484.OneEquation Q484.TraceComplex Q484.OnePlaceFull Q484.ExtensionsFull
open scoped NumberField

open Q484.Local Q484.Crystal Q484.Division NumberField IsDedekindDomain
theorem goodMarkedScaleModel {I : Type} [LinearOrder I] [Fintype I]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {L : Type} [Field L] [NumberField L] (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 L)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] (d : ℕ) {k : ℕ} (hk : 0 < k)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (extra : ℕ := 0) :
    ∃ c : ℕ, Fintype.card (I ⊕ (Bool × Fin 2)) + extra ≤ c ∧ ∀ᶠ m : ℕ in atTop,
    let p := ⌈smoothR m^31⌉₊
    let q₁ := ⌊((m^k : ℕ):ℝ)^δ⌋₊
    ∀ [NeZero (m^k)] {F : Type} [Field F] [NumberField F] [Algebra L F]
      [IsScalarTower ℚ L F] [Nonempty (Fin ⌈(X m)^3⌉₊)],
    let recv := receivingPlaces F place
    ∀ (G₀ B₀ : Over (Spec (.of L))) [GrpObj G₀] [IsCommMonObj G₀] [GrpObj B₀] [IsCommMonObj B₀]
    (Rstar : schemePoints G₀ (Over.mk (𝟙 (Spec (.of L)))))
    (deg : ℕ) (θ : ℝ) (power c₀ : ℕ) (E C₀ u T A C : ℝ)
    (e : Fin d ≃ Col I (PairIndex I))
    (Q : schemePoints G₀ (Over.mk (fieldSpecMap L F)))
    (hQ : m^k • Q = restrictPoints G₀ (fieldPointArrow L F) Rstar)
    (basis : killedBy (m^k) (schemePoints G₀ (Over.mk (fieldSpecMap L F))) ≃+ TorsionCoords I (m^k))
    (β : killedBy (m^k) (schemePoints B₀ (Over.mk (fieldSpecMap L F))) ≃+ ZMod (m^k) × ZMod (m^k))
    (w₀ : Col I (PairIndex I) → ℂ)
    (σ : F →ₐ[ℚ] ℂ) (imag : L) (himag : imag^2 = -1)
    (idx : Fin (k*(⌈X m^3⌉₊*d)) ≃ Fin k × (Fin ⌈(X m)^3⌉₊) × Fin d)
    (M V : Fin k → Matrix (Fin d) (Fin d) ℂ) (hVM : ∀ t, V t * M t = 1)
    (hbase : (Fin k → Fin d) → L)
    (h₀ : (Fin k → Fin d) → F) (hbase₀ : ∀ i, h₀ i = algebraMap L F (hbase i))
    (hdir : globalFullTransform M (fun i => σ (h₀ i)) = fun x => ∏ t, (w₀ ∘ e) (x t))
    (ζ : F) (hζ : σ ζ = ZMod.stdAddChar (1 : ZMod (m^k))) (hroot : ζ ^ (m^k) = 1)
    (B b : ℝ) (hB : 1 ≤ B) (hB' : B ≤ (m:ℝ)^A) (hb : 1 ≤ b) (hb' : b ≤ (m:ℝ)^A)
    (hM : ∀ t i j, ‖M t i j‖ ≤ B) (hV : ∀ t i j, ‖V t i j‖ ≤ B)
    (hdv : ∀ i, (c₀:F)*h₀ i ∈ (integralClosure ℤ F).toSubring)
    (hall : ∀ ψ : F →+* ℂ, ∀ i, ‖ψ (h₀ i)‖ ≤ b) (hb₁ : b ≤ (m:ℝ)^power) (hB₁ : B ≤ (m:ℝ)^power)
    {T₁ P₁ : Type} (denom : T₁ → P₁)
    (proj : ZMod (m^k) → schemePoints G₀ (Over.mk (fieldSpecMap L F)) → (Bool → Fin 2 → schemePoints B₀ (Over.mk (fieldSpecMap L F))) → T₁ → P₁ → F)
    (hpj : ∀ (g₁ : F ≃ₐ[L] F) a z Y t, ∃ v : Fˣ, ∀ j,
      g₁ (proj a z Y t j) = (v : F) * proj a (g₁ • z) (fun s i => g₁ • Y s i) t j)
    (recvHeight : ℝ)
    (fw : complexBallApproximation F)
    (B₁ : ℕ)
    (badF : (FinitePlace F) → Finset (Fin d → ZMod (m^k))) (badF' : (InfinitePlace F) → Finset (Fin d → ZMod (m^k)))
    (haarch : ∀ w x, (Finset.univ.filter fun a : (I ⊕ (Bool × Fin 2)) → (ZMod (m^k) × ZMod (m^k)) => x + orbitShiftRow e a ∈ badF' w).card * q₁ ≤
      Fintype.card ((I ⊕ (Bool × Fin 2)) → (ZMod (m^k) × ZMod (m^k))))
    (hbrecv : ∀ w ∈ recv, ∀ x, (Finset.univ.filter fun a : (I ⊕ (Bool × Fin 2)) → (ZMod (m^k) × ZMod (m^k)) => x + orbitShiftRow e a ∈ badF w).card * q₁ ≤
      Fintype.card ((I ⊕ (Bool × Fin 2)) → (ZMod (m^k) × ZMod (m^k))))
    (loci : (FinitePlace F) → (Fin d → ZMod (m^k)) → (I ⊕ (Bool × Fin 2)) → Finset (ZMod (m^k) × ZMod (m^k)))
    (hloc : ∀ l ∉ recv, ∀ x, (∑ j, (loci l x j).card) ≤ c)
    (ho : ∀ l ∉ recv, ∀ x y, y (e.symm .scalar) = 0 → (∀ j, y (e.symm (.center j)) = 0) →
      x+y ∈ badF l → ∃ j, orbitShiftPair e j (x+y) ∈ loci l x j) 
    (side : Bool) (H : ℝ) (hh : 0 ≤ H) (hb₂ : ballThreshold F + (p^2:ℕ) * H ≤ B₁ * Real.log 2)
    (a : (Fin k × (Fin ⌈(X m)^3⌉₊)) × BoundedFrequency d m → (Fin d → ZMod (m^k)) → (Fin d → ℕ) → F)
    (hrow : ∀ i, jointEnvelope (K := F) (fun z => ∃ u k, (∑ j, k j) ≤ jetOrder m ∧ a u i k = z) H)
    (b₁ : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (reg : ∀ (l : FinitePlace F) u i, i ∉ badF l → i ∉ pureSet β e side → ∀ k, (∑ j, k j) ≤ jetOrder m →
      l (a u i k) ≤ (2 : ℝ) ^ b₁ l)
    (reg' : ∀ (l : InfinitePlace F) u i, i ∉ badF' l → i ∉ pureSet β e side → ∀ k, (∑ j, k j) ≤ jetOrder m →
      ‖l.embedding (a u i k)‖ ≤ (2 : ℝ) ^ aa l)
    (A₁ Hbudget : ℝ) (hA₁ : 0 ≤ A₁)
    (hcst : 1 + ((c+2:ℕ):ℝ) * ((((p^2:ℕ) : ℝ)+1)^(c+2) * ((((p^2:ℕ) : ℝ)+1)^(c+2) + 1)) ≤ (2 : ℝ) ^ A₁)
    (hb₀ : ∀ w, 0 ≤ b₁ w) (haa : ∀ w, 0 ≤ aa w)
    (hbudget : ∀ q, coefficientCost q b₁ aa ≤ Hbudget)
    (hrate : ∀ v : ↥(primesOverFinset place (𝓞 F)), b₁ (FinitePlace.mk (vPrime (NeZero.ne place) v)) ≤
        receivingCost q recvHeight (FinitePlace.mk (vPrime (NeZero.ne place) v)))
       (aMax : ℝ) (hmax : ∀ v, aa v ≤ aMax)
    (hcost : (B₁ + Hbudget + Real.log (((p^2:ℕ).factorial : ℝ)^(c+2)) / Real.log 2 + A₁) *
      Real.log 2 ≤ (m:ℝ)*(smoothR m)^u*Real.log 2)
    (hbound : (2:ℝ)^aMax + ((c+2:ℕ):ℝ) * ((((p^2:ℕ):ℝ)+1)^(c+2) *
      ((2:ℝ)^aMax * (((p^2:ℕ):ℝ)+1)^(c+2) + 1)) ≤ (2:ℝ)^((m:ℝ)*(smoothR m)^u))
    (bad : ℕ) (hbad : (bad:ℝ) + (Fintype.card (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))):ℝ) * (2 * ((c+2:ℕ):ℝ)) / (smoothR m)^31 ≤
      C*((smoothR m)^30)⁻¹*Fintype.card (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))))
    (hfield : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (m:ℝ)^(k * (labelExponent I + 2) + 1))
    (ℓ : ℕ) (hℓ : ℓ ≤ m^2) (hl : 0 < ℓ) (hs : 1 ≤ smoothR m)
    (hn : ℓ * ⌊smoothR m⌋₊ ^ 40 ≤ m^k)
    ,
    let point := orbitProjectiveGrid Q basis β e 1 proj
    let act := columnProduct (columnLinear (m^k) (restrictPoints G₀ (fieldPointArrow L F) Rstar) Q hQ
      (fun g : F ≃ₐ[L] F => smul_extendPoints g Rstar) basis) (pureRepresentation (m^k) β)
    let left := fun (r : (Fin k × (Fin ⌈(X m)^3⌉₊))) (w : BoundedFrequency d m) =>
      productJet (jetOrder m) (fun x : (Multiplicative (Fin d → ZMod (m^k))) => a (r,w) x.toAdd)
    (∀ (χ : (Multiplicative (Fin d → ZMod (m^k))) → (Multiplicative (Fin d → ZMod (m^k))) →* Fˣ), (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
      ∀ (r : (Fin k × (Fin ⌈(X m)^3⌉₊))) (w : BoundedFrequency d m), ∃ L' E' : Matrix (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))) (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))) ℂ,
      (left r w).map σ.toRingHom = frequencyIdeal σ.toRingHom (fun _ => χ) divisionQ
        divisionQ_bijective (fun a => M a.1) (jetOrder m) r w + L' + E' ∧
      L'.rank ≤ bad ∧ ∀ i j, ‖E' i j‖ ≤ (2:ℝ)^(-((m:ℝ)*(smoothR m)^T))) →
    let R := ⌊smoothR m⌋₊
    let P := (m:ℝ)*((deg:ℝ)^((1+θ)/2))^(2*exponent d k)
    (3 * (ℓ * R ^ 40) : ℕ) ≤ P*(smoothR m)^C₀ →
    (∀ (r : (Fin k × (Fin ⌈(X m)^3⌉₊))) (w : BoundedFrequency d m),
      ∃ (pol : (Fin d → ℕ) → MvPolynomial (T₁ × P₁) L)
        (chart cut : Finset (Multiplicative (Fin d → ZMod (m^k)))) (Ω : Set (Fin d → ℝ)) (radius₁ : ℝ) (H bits : ℕ)
        (f : (Fin d → ℂ) → ℂ),
      chart.card * R^40 ≤ Fintype.card (Multiplicative (Fin d → ZMod (m^k))) ∧ cut.card * R^40 ≤ Fintype.card (Multiplicative (Fin d → ZMod (m^k))) ∧
      retainedJets Ω radius₁ ℓ H bits (jetOrder m) (symbolDirections (M r.1)) f ∧
      (Fintype.card (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))):ℝ)*(1/2:ℝ)^bits ≤ (2:ℝ)^(-(P*(smoothR m)^(2:ℝ))) ∧
      (2*(m:ℝ)^2+1)^d * 2^H ≤ 2^(P*(smoothR m)^C₀) ∧
      (∀ x ∉ cut, 3 * radius₁ ≤ Metric.infDist (Q484.FourierCut.gridPoint (residuePoint x.toAdd)) Ωᶜ) ∧
      (∀ x ∉ chart, ∀ t, point x t (denom t) ≠ 0) ∧
      (∀ x, (∀ t, point x t (denom t) ≠ 0) → ∀ i : Fin d → ℕ, (∑ j, i j) ≤ jetOrder m →
        a (r,w) x.toAdd i = orbitBaseJet denom (point x) (pol i)) ∧
      ∀ x, (∀ t, point x t (denom t) ≠ 0) →
        3 * radius₁ ≤ Metric.infDist (Q484.FourierCut.gridPoint (residuePoint x.toAdd)) Ωᶜ →
        ∀ i : Fin d → ℕ, (∑ j, i j) ≤ jetOrder m →
          σ (a (r,w) x.toAdd i) = holoMultiDeriv (symbolDirections (M r.1)) i f
            (fun j => (Q484.FourierCut.gridPoint (residuePoint x.toAdd) j : ℂ)) /
              ∏ j, ((i j).factorial : ℂ)) →
    ModelAt L F k d m ((deg:ℝ)^((1+θ)/2)) (k * (labelExponent I + 2) + 1) power c₀ E ((2:ℝ)^30*((2*d+2:ℕ) + ((2*(c+2):ℕ):ℝ)))
      C₀ u T A C ⊥ (fun g₁ => orbitGridUnit e (act g₁)) (w₀ ∘ e) := by
  obtain ⟨c,hj,ev⟩ := orbitShiftEventually (I := I) place d hk hδ hδ' (extra := extra)
  refine ⟨c,hj,?_⟩
  filter_upwards [ev] with m hm
  intro p q₁ _ F _ _ _ _ _ recv G₀ B₀ _ _ _ _ Rstar deg θ power c₀ E C₀ u T A C e Q hQ basis β w₀
    σ imag himag idx M V hVM hbase h₀ hbase₀ hdir ζ hζ hroot B b hB hB' hb hb' hM hV hdv hall hb₁ hB₁
    T₁ P₁ denom proj hpj recvHeight fw B₁ badF badF' haarch hbrecv loci hloc ho side H hh hb₂
    a hrow b₁ aa reg reg' A₁ Hbudget hA₁ hcst hb₀ haa hbudget hrate aMax hmax hcost hbound bad hbad
    hfield ℓ hℓ hl hs hn
  obtain ⟨nz,hp,hq,hc,hi,hpop,htest⟩ := hm (F:=F) hfield
  letI : NeZero p := nz
  exact goodMarkedSampleModel G₀ B₀ Rstar deg θ power c₀ E C₀ u T A C e Q hQ basis β w₀
    σ imag himag idx M V hVM hbase h₀ hbase₀ hdir ζ hζ hroot B b hB hB' hb hb' hM hV hdv hall hb₁ hB₁
    denom proj hpj q place recvHeight fw p B₁ c hp recv q₁ hq hc ((Nat.le_add_right _ extra).trans hj) hi hpop htest badF badF'
    haarch hbrecv loci hloc ho side H hh hb₂ a hrow b₁ aa reg reg' A₁ Hbudget hA₁ hcst hb₀ haa hbudget
    hrate aMax hmax hcost hbound bad hbad hfield ℓ hℓ hl hs hn
#print axioms goodMarkedScaleModel
end Q484.Height


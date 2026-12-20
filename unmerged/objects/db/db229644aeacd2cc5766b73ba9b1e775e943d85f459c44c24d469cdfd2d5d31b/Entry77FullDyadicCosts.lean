import Q484.JointCrystal.PureFrameLetter
import Q484.SignedFull.DirectPsiOrbitDenMask
import Q484.SignedFull.DirectPsiRawFlowCoord
import Q484.SignedFull.DirectPsiRawFlowDyadic
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Local Q484.Smooth Q484.AddChange Q484.Mixed NumberField IsDedekindDomain Q484.Division
open scoped NumberField Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
open Q484.Crystal Q484.Height Finset Q484.Readout Q484.Scales Filter
variable {I : Type} [LinearOrder I] [Fintype I] {d : ℕ}
    {Base : Type} [Field Base] [NumberField Base]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})]

open Q484.Height.MarkedProjection Q484.CrystalFull
theorem entry77FullDyadicCosts [IsEmpty I] (T V : Type) [Fintype T] [Fintype V] {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ)
    (e : Fin d ≃ Col I (PairIndex I)) (eF b a : ℕ) (BF : ℝ) {r : ℕ} (hr : 1 ≤ r)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (extra : ℕ := 0) :
    ∃ c : ℕ, Fintype.card (I ⊕ (Bool × Fin 2)) + extra ≤ c ∧ ∀ᶠ i in atTop,
    let m := seq i
    let N := m^(2*r)
    let R := smoothR m
    let Y := (m:ℝ)*R^(b+a+200)
    let q₁ := ⌊(N:ℝ)^ε⌋₊
    ∀ [NeZero N] {F : Type} [Field F] [NumberField F] [Algebra Base F] [IsScalarTower ℚ Base F]
      (_hfield : (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ BF*(m:ℝ)^eF)
      {S K : Type} [Fintype S] [Field K] [Algebra K F],
    let recv := receivingPlaces F place
    ∀ (J : ℕ) (pol : S → MvPolynomial (T × V) K)
      (den : T → V) (vec : Fin d → T × V → MvPolynomial (T × V) K)
      (point : (Fin d → ZMod N) → T → V → F),
    let p := fun u => MvPolynomial.map (algebraMap K F) (pol u)
    let W := fun i j => MvPolynomial.map (algebraMap K F) (vec i j)
    let pt := fun y (j : T × V) => point y j.1 j.2 / point y j.1 (den j.1)
    ∀ (w : ℕ) (hwdeg : ∀ i j, (W i j).totalDegree ≤ w)
    (M G U C : ℝ) (hG : 0 ≤ G) (hU : 0 ≤ U) (hC : 0 ≤ C)
    (bad : FinitePlace F → Finset (Fin d → ZMod N)) (bad' : InfinitePlace F → Finset (Fin d → ZMod N))
    (D : (Fin d → ZMod N) → Ideal (𝓞 F)) (L Z : Ideal (𝓞 F))
    (hD : ∀ y, D y ≠ ⊥) (hL : L ≠ ⊥) (hZ : Z ≠ ⊥)
    (hclear : ∀ y j, IdealClears (D y) (pt y j))
    (hW : ∀ i j m, IdealClears Z ((W i j).coeff m))
    (hord : ∀ v ∉ receivingPlaces F place, ∀ y, y ∉ bad v →
      emultiplicity v.maximalIdeal.asIdeal (D y) ≤ emultiplicity v.maximalIdeal.asIdeal L)
    (bits E : ℕ) (G₀ : ℝ) (A : (Fin d → ZMod N) → InfinitePlace F → ℝ) (A' : InfinitePlace F → ℝ)
    (ρ : F →+* ℂ) (ii : F) (hii : ρ ii = Complex.I)
    (hdyadic : ∀ u j, ∃ x y : ℤ, (2:F)^bits * (p u).coeff j = (x:F)+(y:F)*ii)
    (hG₀ : 0 ≤ G₀) (hcoeff : ∀ (ψ : F →+* ℂ) u j, ‖ψ ((p u).coeff j)‖ ≤ Real.exp G₀)
    (hE : (E:ℝ) ≤ (m:ℝ)*R^(b+7)) (hJ : (J:ℝ) ≤ (m:ℝ)*R^(b+7))
    (hsize : G₀+bits*Real.log 2 ≤ (m:ℝ)*R^(b+7))
    (hdeg : ∀ u, (p u).totalDegree ≤ E)
    (hrec : ∀ (v : ↥(receivingPlaces F place)) y, y ∉ bad v.val →
      let σ := algebraMap F (receiveField F q place ((receivingIndex F place).symm v))
      (∀ i j m, ‖σ ((W i j).coeff m)‖ ≤ Real.exp G) ∧
      (∀ j, ‖σ (pt y j)‖ ≤ Real.exp U))
    (hk : U ≤ M) (hiδ : G + w*U + Real.log q ≤ M)
    (hm : M ≤ R^a)
    (hA : ∀ y v, 0 ≤ A y v) (hA' : ∀ v, 0 ≤ A' v)
    (hfieldMass : ∀ (v : InfinitePlace F) i j,
      simplexMass (MvPolynomial.map v.embedding (W i j)) ≤ C)
    (hall : ∀ (v : InfinitePlace F) y j, ‖v.embedding (pt y j)‖ ≤ Real.exp (A y v))
    (hgood : ∀ (v : InfinitePlace F) y, y ∉ bad' v → ∀ j, ‖v.embedding (pt y j)‖ ≤ Real.exp (A' v))
    (hd : ∀ y, normalizedLogNorm Z + ((w:ℝ)+1)*normalizedLogNorm (D y) ≤ R^a)
    (hl₀ : normalizedLogNorm Z + ((w:ℝ)+1)*normalizedLogNorm L ≤ R^a)
    (hrange : ∀ y, coefficientCost ∅ (fun _ => 0) (A y) +
      coefficientCost ∅ (fun _ => 0) (fun v => psiRawSlope d (Fintype.card (T × V)) w C (A y v)) +
      ((d:ℝ)+1)*Real.log 2 ≤ R^a)
    (hwide : ∀ v, A' v+psiRawSlope d (Fintype.card (T × V)) w C (A' v)+
      ((d:ℝ)+1)*Real.log 2 ≤ R^a)
    (ha : ∀ w x, (univ.filter fun a : (I ⊕ (Bool × Fin 2)) → (ZMod N × ZMod N) => x + orbitShiftRow e a ∈ bad' w).card * q₁ ≤
      Fintype.card ((I ⊕ (Bool × Fin 2)) → (ZMod N × ZMod N)))
    (hb : ∀ w ∈ recv, ∀ x, (univ.filter fun a : (I ⊕ (Bool × Fin 2)) → (ZMod N × ZMod N) => x + orbitShiftRow e a ∈ bad w).card * q₁ ≤
      Fintype.card ((I ⊕ (Bool × Fin 2)) → (ZMod N × ZMod N)))
    (loci : FinitePlace F → (Fin d → ZMod N) → (I ⊕ (Bool × Fin 2)) → Finset (ZMod N × ZMod N))
    (hl : ∀ l ∉ recv, ∀ x, (∑ j, (loci l x j).card) ≤ c)
    (ho : ∀ l ∉ recv, ∀ x y, y (e.symm .scalar) = 0 → (∀ j, y (e.symm (.center j)) = 0) →
      x+y ∈ bad l → ∃ j, orbitShiftPair e j (x+y) ∈ loci l x j),
    jetRowCosts q place J (fun s y k (_ : Unit) => Q484.HeightFull.jetAtPoint den vec pol (point y) s k)
      R c (Y*R^70) (Y*R^70) (Y*R^70) := by
  obtain ⟨c,hc,hev⟩ := psiRawFlowDyadic q place (T × V) scale e eF b a BF hr hε hε' extra
  refine ⟨c,hc,?_⟩
  filter_upwards [hev] with i hi
  intro m N R Y q₁ _ F _ _ _ _ hfield S K _ _ _ recv J pol den vec point p W pt w hwdeg
    M G U C hG hU hC bad bad' D L Z hD hL hZ hclear hW hord bits E G₀ A A' ρ ii hii hdyadic hG₀ hcoeff hE hJ hsize hdeg hrec
    hk hiδ hm hA hA' hfieldMass hall hgood hd hl₀ hrange hwide ha hb loci hl ho
  have raw := hi (F:=F) (K:=F) hfield J p (fun j => some j) MvPolynomial.X
    (hjetField W) W (psiRawFlow_X W) (fun y => MvPolynomial.eval (pt y))
    (by intro y z; simp) w hwdeg M G U C hG hU hC bad bad' D L Z hD hL hZ
    (by simpa using hclear) hW hord bits E G₀ A A' ρ ii hii hdyadic hG₀ hcoeff hE hJ hsize hdeg
    (by simpa using hrec) hk hiδ hm hA hA' hfieldMass (by simpa using hall) (by simpa using hgood)
    hd hl₀ hrange hwide ha hb loci hl ho
  have masked := psiRowCostsMask (fun y => ∀ t, point y t (den t) ≠ 0) raw
  have eq (u : S) (y : Fin d → ZMod N) (k : Fin d → ℕ) :
      Q484.HeightFull.jetAtPoint den vec pol (point y) u k =
        @ite F (∀ t, point y t (den t) ≠ 0) (Classical.propDecidable _)
          (letterCoeff (p u) (fun j => algebraicJet (fun l => hjetField W l) (MvPolynomial.eval (pt y)) (MvPolynomial.X j)) k)
        0 := by
    split
    · next h =>
      simpa only [MvPolynomial.aeval_eq_eval, p, W, pt] using
        Q484.JointCrystal.pureFrameLetter den vec pol (point y) h u k
    · next h => exact if_neg h
  simp only [eq]
  exact masked
#print axioms entry77FullDyadicCosts
end Q484.Signed.Direct


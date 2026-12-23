import JMapBridgeU15ResidueGraphDivisibility
import JMapBridgeU15SameFieldPointPullback

namespace Q484.CrystalFull
open Filter Q484.Crystal MvPolynomial IsLocalRing CategoryTheory
universe u v w
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192

/- U15comm 2860–63 在同一特殊纤维上以原约化图和局部弦律消去 gb、law。
原标记 marks 贯穿平移覆盖。实际几何箭头、复合、忠实性与同基晶体矩阵
仍须实例化 pts、hb、hσ、hβφ、hφβ、faithful、F、x、hα、h₀。
仅使用剩余域上的图点存在性，不从约化整除推断整数环上的整除。 -/
theorem u15ResidueGraphMatrixWithoutLift {R : Type*} [CommRing R] [IsLocalRing R]
    (p : ℕ) [Fact p.Prime] [CharP (ResidueField R) p]
    [Algebra (ZMod p) (ResidueField R)] [Algebra.IsAlgebraic (ZMod p) (ResidueField R)]
    [IsAlgClosed (ResidueField R)]
    (k₀ : Subfield (ResidueField R)) [Finite k₀]
    (r₀ : ℕ) (hr₀ : 0 < r₀) (hcard : Nat.card k₀ = p ^ r₀)
    [DecidableEq (ResidueField R)]
    (D : WeierstrassCurve (ResidueField R)) [D.IsElliptic]
    [Infinite D.toAffine.Point] (U : Bool × Bool → MvPolynomial Bool R)
    (b : AddMonoid.End D.toAffine.Point)
    (gb : represents D (MvPolynomial.map (residue R) ∘ U) b)
    {I : Type*} [Finite I] (marks : I → D.toAffine.Point)
    (law :
      let G := onGraph D.toAffine
        (fun j => MvPolynomial.map (residue R) (U (false,j)))
        (fun j => MvPolynomial.map (residue R) (U (true,j)))
      ∀ x u, G x u → ∀ᶠ y in cofinite, ∀ v w, G y v → G (x+y) w → w = u + v) :
    ∃ n : ℕ, 0 < n ∧ r₀ ∣ n ∧
      ∃ k : ℕ → Subfield (ResidueField R),
      (∀ l l' : ℕ, 0 < l → l ∣ l' → k l ≤ k l') ∧
      ∀ l : ℕ, 0 < l →
      let K := k l
      let q := Nat.card K
      let Ubar := MvPolynomial.map (residue R) ∘ U
      Finite K ∧ k₀ ≤ K ∧ q = p ^ (n*l) ∧
      ∃ (V : WeierstrassCurve K) (P : Bool × Bool → MvPolynomial Bool K),
        V.map K.subtype = D ∧
        (∀ j, MvPolynomial.map K.subtype (P j) = Ubar j) ∧
        (∀ j, (P j).support = (Ubar j).support) ∧
        (∀ j e, K.subtype ((P j).coeff e) = (Ubar j).coeff e) ∧
      ∃ σ : AddMonoid.End D.toAffine.Point, Function.Injective σ ∧
    (∀ z : D.toAffine.Point, z ≠ 0 → ∀ j,
      affineCoords D.toAffine (σ z) j = (affineCoords D.toAffine z j)^q) ∧
    ∀ {C : Type v} [Category.{w} C] {X : C} {L : Type u} [CommRing L]
    (β φ : X ⟶ X) (pts : (X ⟶ X) → (D.toAffine.Point →+ D.toAffine.Point))
    (hb : pts β = b) (hσ : pts φ = σ)
    (hβφ : pts (β ≫ φ) = (pts φ).comp (pts β))
    (hφβ : pts (φ ≫ β) = (pts β).comp (pts φ))
    (faithful : pts (β ≫ φ) = pts (φ ≫ β) → β ≫ φ = φ ≫ β)
    (F : Cᵒᵖ ⥤ ModuleCat.{u} L) (x : (L × L) ≃ₗ[L] F.obj (.op X))
    (Aα F₀ : Matrix (Fin 2) (Fin 2) L)
    (hα : arrowCrysMatrix F x x β = Aα) (h₀ : arrowCrysMatrix F x x φ = F₀),
    let good := fun z : D.toAffine.Point => z ≠ 0 ∧ b z ≠ 0 ∧ ∀ j : Bool,
      MvPolynomial.eval (affineCoords D.toAffine z) (MvPolynomial.map (residue R) (U (true,j))) ≠ 0 ∧
      ∀ t : Bool → R, affineCoords D.toAffine z = residue R ∘ t →
        IsUnit (MvPolynomial.eval t (U (true,j)))
    let graph := fun z => onGraph D.toAffine
      (fun j => MvPolynomial.map (residue R) (U (false,j)))
      (fun j => MvPolynomial.map (residue R) (U (true,j))) z (b z)
    (∀ z, b (σ z) = σ (b z)) ∧
    (∃ y w : D.toAffine.Point, (good y ∧ graph y) ∧ (good w ∧ graph w) ∧
      (∀ i, good (marks i + w) ∧ graph (marks i + w)) ∧
      (∀ z, (good (z+y) ∧ graph (z+y)) ∨ (good (z+w) ∧ graph (z+w))) ∧
      (PrimeSpectrum.basicOpen (pdFx D.toAffine) : Set (PrimeSpectrum D.toAffine.CoordinateRing)) ∪
        (PrimeSpectrum.basicOpen (pdFy D.toAffine) : Set (PrimeSpectrum D.toAffine.CoordinateRing)) = Set.univ) ∧
    β ≫ φ = φ ≫ β ∧ Aα * F₀ = F₀ * Aα := by
  let G := onGraph D.toAffine
    (fun j => MvPolynomial.map (residue R) (U (false,j)))
    (fun j => MvPolynomial.map (residue R) (U (true,j)))
  have dense : ∀ᶠ z in cofinite, G z (b z) := gb
  have identify (z u : D.toAffine.Point) (hu : G z u) : b z = u := by
    have inj : Function.Injective (fun t : D.toAffine.Point => z + t) :=
      fun _ _ h => add_left_cancel h
    have shifted : ∀ᶠ t in cofinite, G (z+t) (b (z+t)) :=
      inj.tendsto_cofinite.eventually dense
    obtain ⟨t, ht, hzt, chord⟩ := (dense.and (shifted.and (law z u hu))).exists
    have e : b (z+t) = u + b t := chord _ _ ht hzt
    rw [map_add] at e
    exact add_right_cancel e
  have existsPoint :=
    (u15ResidueGraphDivisibility D (MvPolynomial.map (residue R) ∘ U) b gb).2
  obtain ⟨n, hn, hd, k, tower, layers⟩ :=
    u15SameFieldPointPullback p k₀ r₀ hr₀ hcard D U b gb marks
  refine ⟨n, hn, hd, k, tower, ?_⟩
  intro l hl K q Ubar
  obtain ⟨hf, hinc, hq, V, P, hD, hP, hs, he, σ, inj, coords, pull⟩ := layers l hl
  refine ⟨hf, hinc, hq, V, P, hD, hP, hs, he, σ, inj, coords, ?_⟩
  intro C cat X L ringL β φ pts hb hσ hβφ hφβ faithful F x Aα F₀ hα h₀
  refine pull β φ pts hb hσ hβφ hφβ faithful F x Aα F₀ hα h₀ ?_
  intro z hz
  obtain ⟨u, hu⟩ := existsPoint z hz.1 (fun j => (hz.2.2 j).1)
  change G z (b z)
  rw [identify z u hu]
  exact hu

end Q484.CrystalFull

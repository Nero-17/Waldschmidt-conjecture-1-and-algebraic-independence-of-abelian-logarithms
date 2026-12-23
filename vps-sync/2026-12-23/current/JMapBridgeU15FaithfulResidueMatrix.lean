import JMapBridgeU15ResidueGraphMatrixWithoutLift
import JMapBridgeU15FaithfulPointTransport

namespace Q484.CrystalFull
open Filter Q484.Crystal MvPolynomial IsLocalRing CategoryTheory
universe u v w t
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192

/- U15comm 2860–63：在原剩余域图和同一塔每层的矩阵调用处，使用实际
几何点函子 P、忠实性及点辨认 e。原 D、U、b、gb、marks、law 与剩余域
数据须由实际约化给出。由同一层的 β、φ 及作用辨认消去 hb、hσ；
用实际晶体实现 F、同一基 x 和矩阵辨认 hα、h₀ 回填。 -/
theorem u15FaithfulResidueMatrix {R : Type*} [CommRing R] [IsLocalRing R]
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
      ∃ (V : WeierstrassCurve K) (poly : Bool × Bool → MvPolynomial Bool K),
        V.map K.subtype = D ∧
        (∀ j, MvPolynomial.map K.subtype (poly j) = Ubar j) ∧
        (∀ j, (poly j).support = (Ubar j).support) ∧
        (∀ j e, K.subtype ((poly j).coeff e) = (Ubar j).coeff e) ∧
      ∃ σ : AddMonoid.End D.toAffine.Point, Function.Injective σ ∧
    (∀ z : D.toAffine.Point, z ≠ 0 → ∀ j,
      affineCoords D.toAffine (σ z) j = (affineCoords D.toAffine z j)^q) ∧
    ∀ {C : Type v} [Category.{w} C] {X : C} {L : Type u} [CommRing L]
    (P : C ⥤ ModuleCat.{t} ℤ) [P.Faithful] (e : P.obj X ≃+ D.toAffine.Point)
    (β φ : X ⟶ X) (hb : u15PointAction P e β = b) (hσ : u15PointAction P e φ = σ)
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
  obtain ⟨n, hn, hd, k, tower, layers⟩ :=
    u15ResidueGraphMatrixWithoutLift p k₀ r₀ hr₀ hcard D U b gb marks law
  refine ⟨n, hn, hd, k, tower, ?_⟩
  intro l hl K q Ubar
  obtain ⟨hf, hinc, hq, V, poly, hD, hP, hs, he, σ, inj, coords, pull⟩ := layers l hl
  refine ⟨hf, hinc, hq, V, poly, hD, hP, hs, he, σ, inj, coords, ?_⟩
  intro C cat X L ringL P faith e β φ hb hσ F x Aα F₀ hα h₀
  obtain ⟨_, hβφ, hφβ, _, faithful⟩ := u15FaithfulPointTransport P e β φ
  exact pull β φ (u15PointAction P e) hb hσ hβφ hφβ faithful F x Aα F₀ hα h₀

#print axioms u15FaithfulResidueMatrix
end Q484.CrystalFull

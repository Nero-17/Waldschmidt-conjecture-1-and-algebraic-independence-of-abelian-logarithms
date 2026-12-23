import JMapBridgeU15OriginalGraphFrobPeriod
import JMapBridgeU15FiniteFixedSubfields
import JMapBridgeU15DescendSameGraph
import JMapBridgeU15MarkedGeometricPullback

namespace Q484.CrystalFull
open Q484.Crystal MvPolynomial IsLocalRing CategoryTheory
universe u v w
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192

/- U15comm 2782–84、2860–63 调用 u15ResidueGraphMatrixComm。
用实际整数环 R 的特殊纤维、原图 U、原剩余域 k₀ 与标记列实例化。
选定正倍数及其固定域后，以该基数的几何 Frobenius 消去 σ、inj、coords；
用原图分母图册给出 good → graph。以原几何复合和点实现消去 pts、
hb、hσ、hβφ、hφβ、faithful，用同一晶体和参考列消去 hα、h₀。
数域与局部域扩张仍由父卡实现，2874–80 的原 p 次算子另行保留。 -/
theorem u15ResidueGraphMatrixComm {R : Type*} [CommRing R] [IsLocalRing R]
    (p : ℕ) [Fact p.Prime] [CharP (ResidueField R) p]
    [Algebra (ZMod p) (ResidueField R)] [Algebra.IsAlgebraic (ZMod p) (ResidueField R)]
    [IsAlgClosed (ResidueField R)]
    (k₀ : Subfield (ResidueField R)) [Finite k₀]
    (r₀ : ℕ) (hr₀ : 0 < r₀) (hcard : Nat.card k₀ = p ^ r₀)
    [DecidableEq (ResidueField R)]
    (D : WeierstrassCurve (ResidueField R)) [D.toAffine.IsElliptic]
    [Infinite D.toAffine.Point] (U : Bool × Bool → MvPolynomial Bool R)
    (b : AddMonoid.End D.toAffine.Point)
    (gb : represents D (MvPolynomial.map (residue R) ∘ U) b)
    {I : Type*} [Finite I] (marks : I → D.toAffine.Point)
    :
    ∃ n : ℕ, 0 < n ∧ r₀ ∣ n ∧
      ∃ k : ℕ → Subfield (ResidueField R),
      (∀ l l' : ℕ, 0 < l → l ∣ l' → k l ≤ k l') ∧
      ∀ l : ℕ, 0 < l →
      let K := k l
      let q := Nat.card K
      let Ubar := MvPolynomial.map (residue R) ∘ U
      Finite K ∧ k₀ ≤ K ∧ q = p ^ (n*l) ∧
      (∃ (V : WeierstrassCurve K) (P : Bool × Bool → MvPolynomial Bool K),
        V.map K.subtype = D ∧
        (∀ j, MvPolynomial.map K.subtype (P j) = Ubar j) ∧
        (∀ j, (P j).support = (Ubar j).support) ∧
        ∀ j e, K.subtype ((P j).coeff e) = (Ubar j).coeff e) ∧
      ∀ (σ : AddMonoid.End D.toAffine.Point) (inj : Function.Injective σ)
    (coords : ∀ z : D.toAffine.Point, z ≠ 0 → ∀ j,
      affineCoords D.toAffine (σ z) j = (affineCoords D.toAffine z j)^q)
    {C : Type v} [Category.{w} C] {X : C} {L : Type u} [CommRing L]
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
    (∀ z, good z → graph z) →
    (∀ z, b (σ z) = σ (b z)) ∧
    (∃ y w : D.toAffine.Point, (good y ∧ graph y) ∧ (good w ∧ graph w) ∧
      (∀ i, good (marks i + w) ∧ graph (marks i + w)) ∧
      (∀ z, (good (z+y) ∧ graph (z+y)) ∨ (good (z+w) ∧ graph (z+w))) ∧
      (PrimeSpectrum.basicOpen (pdFx D.toAffine) : Set (PrimeSpectrum D.toAffine.CoordinateRing)) ∪
        (PrimeSpectrum.basicOpen (pdFy D.toAffine) : Set (PrimeSpectrum D.toAffine.CoordinateRing)) = Set.univ) ∧
    β ≫ φ = φ ≫ β ∧ Aα * F₀ = F₀ * Aα := by
  obtain ⟨n,hn,hd,period⟩ := u15OriginalGraphFrobPeriod p D U r₀ hr₀
  let k := fun l : ℕ => u15FixedSubfield (ResidueField R) p (n*l)
  obtain ⟨mem,fields,tower⟩ := u15FiniteFixedSubfields p k₀ r₀ n hr₀ hn hcard hd
  refine ⟨n,hn,hd,k,tower,?_⟩
  intro l hl K q Ubar
  obtain ⟨hf,hq,hinc⟩ := fields l hl
  obtain ⟨h₁,h₂,h₃,h₄,h₆,hU⟩ := period l hl
  refine ⟨hf,hinc,hq,?_,?_⟩
  · refine u15DescendSameGraph D Ubar K ((mem l _).mpr h₁)
      ((mem l _).mpr h₂) ((mem l _).mpr h₃) ((mem l _).mpr h₄)
      ((mem l _).mpr h₆) ?_
    intro j e
    apply (mem l ((Ubar j).coeff e)).mpr
    simp only [Ubar, Function.comp_apply, MvPolynomial.coeff_map]
    exact (hU j e).symm
  · intro σ inj coords C cat X L ringL β φ pts hb hσ hβφ hφβ faithful F x Aα F₀ hα h₀
    have fixed : ∀ t m, residue R ((U t).coeff m) = (residue R ((U t).coeff m))^q := by
      have eq : q = p ^ (n*l) := hq
      rw [eq]
      exact hU
    exact u15MarkedGeometricPullback D U b gb marks σ inj p (n*l) q hq coords fixed
      β φ pts hb hσ hβφ hφβ faithful F x Aα F₀ hα h₀

#print axioms u15ResidueGraphMatrixComm
end Q484.CrystalFull

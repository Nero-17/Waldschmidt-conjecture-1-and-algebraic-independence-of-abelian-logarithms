import JMapBridgeU15ActualPointFrob
import JMapBridgeU15ResidueGraphMatrixComm

namespace Q484.CrystalFull
open Q484.Crystal MvPolynomial IsLocalRing CategoryTheory
universe u v w
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192

/- U15comm 2860–63 在原图下降后调用 u15SameFieldPointPullback。
用原整数环、剩余域、曲线、图多项式和标记实例化 R,k₀,D,U,b,gb,marks。
所得 σ 由同一 K 上的 V 和 q 构造。原图册仍须证明 good → graph，
实际几何箭头和点实现须消去 pts,hb,hσ,hβφ,hφβ,faithful，
同基晶体识别须消去 F,x,hα,h₀。扩域及原 p 次算子仍归父项。 -/
theorem u15SameFieldPointPullback {R : Type*} [CommRing R] [IsLocalRing R]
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
    (∀ z, good z → graph z) →
    (∀ z, b (σ z) = σ (b z)) ∧
    (∃ y w : D.toAffine.Point, (good y ∧ graph y) ∧ (good w ∧ graph w) ∧
      (∀ i, good (marks i + w) ∧ graph (marks i + w)) ∧
      (∀ z, (good (z+y) ∧ graph (z+y)) ∨ (good (z+w) ∧ graph (z+w))) ∧
      (PrimeSpectrum.basicOpen (pdFx D.toAffine) : Set (PrimeSpectrum D.toAffine.CoordinateRing)) ∪
        (PrimeSpectrum.basicOpen (pdFy D.toAffine) : Set (PrimeSpectrum D.toAffine.CoordinateRing)) = Set.univ) ∧
    β ≫ φ = φ ≫ β ∧ Aα * F₀ = F₀ * Aα := by
  obtain ⟨n, hn, hd, k, tower, layers⟩ :=
    u15ResidueGraphMatrixComm p k₀ r₀ hr₀ hcard D U b gb marks
  refine ⟨n, hn, hd, k, tower, ?_⟩
  intro l hl K q Ubar
  obtain ⟨hf, hinc, hq, ⟨V, P, hD, hP, hs, he⟩, pull⟩ := layers l hl
  letI : Finite K := hf
  obtain ⟨σ, inj, coords⟩ :=
    u15ActualPointFrob p (n*l) (Nat.mul_pos hn hl) K hq V D hD
  refine ⟨hf, hinc, hq, V, P, hD, hP, hs, he, σ, inj, coords, ?_⟩
  intro C cat X L ringL β φ pts hb hσ hβφ hφβ faithful F x Aα F₀ hα h₀
  exact pull σ inj coords β φ pts hb hσ hβφ hφβ faithful F x Aα F₀ hα h₀

#print axioms u15SameFieldPointPullback
end Q484.CrystalFull

import JMapBridgeU15SpecializedGoodGraph
import JMapBridgeU15SameFieldPointPullback

namespace Q484.CrystalFull
open Q484.Crystal MvPolynomial IsLocalRing CategoryTheory Filter
universe u v w
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192

/- U15comm 2860–63，在原图下降后调用 u15GoodGraphMatrixComm。
由原积分模型和标记给出 R,W,D,hD,U,b,gb,marks，原有限域给出 p,k₀,r₀,hr₀,hcard。
由原图清分母等式及特化弦律消去 eq,law。此处从同一个 good 谓词推出图值，
代入同层 K 的 q 次点作用，原样保留所选 y,w 和全部标记。
用实际几何箭头 β,φ 和点实现消去 pts,hb,hσ,hβφ,hφβ,faithful，
用晶体拉回及同一整基消去 F,x,Aα,F₀,hα,h₀，取最后一项作矩阵交换。
扩域、原 p 次算子的识别及后续搬运仍归 U15，原件回接后重验。 -/
theorem u15GoodGraphMatrixComm {R : Type*} [CommRing R] [IsLocalRing R]
    (p : ℕ) [Fact p.Prime] [CharP (ResidueField R) p]
    [Algebra (ZMod p) (ResidueField R)] [Algebra.IsAlgebraic (ZMod p) (ResidueField R)]
    [IsAlgClosed (ResidueField R)]
    (k₀ : Subfield (ResidueField R)) [Finite k₀]
    (r₀ : ℕ) (hr₀ : 0 < r₀) (hcard : Nat.card k₀ = p ^ r₀)
    [DecidableEq (ResidueField R)]
    (W : WeierstrassCurve R) (D : WeierstrassCurve (ResidueField R))
    (hD : W.map (residue R) = D) [D.toAffine.IsElliptic]
    [Infinite D.toAffine.Point] (U : Bool × Bool → MvPolynomial Bool R)
    (b : AddMonoid.End D.toAffine.Point)
    (gb : represents D (MvPolynomial.map (residue R) ∘ U) b)
    (eq : planeEquation W ∣ planeCleared W (U (false,false)) (U (true,false))
      (U (false,true)) (U (true,true)))
    (law : let P := fun j => MvPolynomial.map (residue R) (U (false,j))
           let Q := fun j => MvPolynomial.map (residue R) (U (true,j))
           ∀ x u, onGraph D.toAffine P Q x u → ∀ᶠ y in cofinite, ∀ v w,
             onGraph D.toAffine P Q y v → onGraph D.toAffine P Q (x+y) w → w = u + v)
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
    (∀ z, b (σ z) = σ (b z)) ∧
    (∃ y w : D.toAffine.Point, (good y ∧ graph y) ∧ (good w ∧ graph w) ∧
      (∀ i, good (marks i + w) ∧ graph (marks i + w)) ∧
      (∀ z, (good (z+y) ∧ graph (z+y)) ∨ (good (z+w) ∧ graph (z+w))) ∧
      (PrimeSpectrum.basicOpen (pdFx D.toAffine) : Set (PrimeSpectrum D.toAffine.CoordinateRing)) ∪
        (PrimeSpectrum.basicOpen (pdFy D.toAffine) : Set (PrimeSpectrum D.toAffine.CoordinateRing)) = Set.univ) ∧
    β ≫ φ = φ ≫ β ∧ Aα * F₀ = F₀ * Aα := by
  have graphAt := u15SpecializedGoodGraph W D hD U b gb eq law
  obtain ⟨n, hn, hd, k, tower, layers⟩ :=
    u15SameFieldPointPullback p k₀ r₀ hr₀ hcard D U b gb marks
  refine ⟨n, hn, hd, k, tower, ?_⟩
  intro l hl K q Ubar
  obtain ⟨hf, hinc, hq, V, P, hV, hP, hs, he, σ, inj, coords, pull⟩ := layers l hl
  refine ⟨hf, hinc, hq, V, P, hV, hP, hs, he, σ, inj, coords, ?_⟩
  intro C cat X L ringL β φ pts hb hσ hβφ hφβ faithful F x Aα F₀ hα h₀ good graph
  have agrees : ∀ z, good z → graph z :=
    fun z hz => graphAt z hz.1 (fun j => (hz.2.2 j).1)
  exact pull β φ pts hb hσ hβφ hφβ faithful F x Aα F₀ hα h₀ agrees

#print axioms u15GoodGraphMatrixComm
end Q484.CrystalFull

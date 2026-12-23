import JMapSevenN7OriginalHyperplaneLift
import JMapSevenN7FullSchemeCorpetInput
import JMapSevenN7IntrinsicFullRadius

open Filter
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Projection.ProjectiveChart
open Q484.Main Q484.Geometry
open scoped CategoryTheory.MonObj TensorProduct
namespace Q484.PackSeven
noncomputable section
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 500000

private theorem n7UniformBridgeLevel {I X : Type} [Fintype I]
    (valid : I → X → Prop) (bad : X → Prop) (d : X → ℝ) (ρ : ℝ)
    (hp : 0 < ρ) (hs : ρ ≤ 1)
    (sep : ∀ j (P : ℕ → X), (∀ n, valid j (P n)) →
      (∀ m : ℕ, 1 ≤ m → ∀ᶠ n in atTop, d (P n) < ρ^m) →
      ∀ᶠ n in atTop, ¬ bad (P n)) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ j x, valid j x → d x < ρ^m → ¬ bad x := by
  classical
  have each (j : I) : ∃ m : ℕ, ∀ x, valid j x → d x < ρ^m → ¬ bad x := by
    by_contra h
    have fail (n : ℕ) : ∃ x, valid j x ∧ d x < ρ^(n+1) ∧ bad x := by
      by_contra no
      exact h ⟨n+1, fun x hx hd hb => no ⟨x,hx,hd,hb⟩⟩
    choose P hv using fail
    have ev := sep j P (fun n => (hv n).1) (by
      intro m _
      filter_upwards [eventually_ge_atTop m] with n hn
      exact (hv n).2.1.trans_le (pow_le_pow_of_le_one hp.le hs (by omega)))
    obtain ⟨n,hn⟩ := ev.exists
    exact hn (hv n).2.2
  choose r hr using each
  refine ⟨Finset.univ.sup r + 1, Nat.succ_pos _, ?_⟩
  intro j x hx hd
  have le : r j ≤ Finset.univ.sup r := Finset.le_sup (f := r) (Finset.mem_univ j)
  exact hr j x hx (hd.trans_le (pow_le_pow_of_le_one hp.le hs (Nat.le_succ_of_le le)))

/- N7Model 在固定 i 后、选取局部图 j 之前调用 n7UniformSchemeCriterion。
   唯一未消去的外引 sep : N7FullSchemeCorpetInput 在下面调用 separate 处使用。
   原分离定理入库后，以其对同一模型、同一 G 序列的实例替换 sep，并移除该参数。
   β、arrow、g 均从 n7OriginalHyperplaneLift 原方块取得。 -/
variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]

theorem n7UniformSchemeCriterion (sep : N7FullSchemeCorpetInput)
    (dense : Dense {z : L | IsAlgebraic ℚ_[p] z}) {K : Type} [Field K] [Algebra K L]
    (M : IntermediateField ℚ_[p] L) [FiniteDimensional ℚ_[p] M]
    [Algebra K M] [IsScalarTower K M L] (π : n7_integer_ring M) (hirr : Irreducible π)
    (A : AbelianVariety K) {I : Type} [Fintype I]
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (hproj : f ≫ projection I K = A.variety.hom) (i : I) :
    let ρ := ‖(n7_integer_map M π : L)‖
    ∃ m : ℕ, 1 ≤ m ∧ ∀ j : I,
    let O := n7_integer_ring M
    let V := f ⁻¹ᵁ U K j
    let d := fun k : I => f.app (U K j) (sectionEquiv K j (ratio K j k))
    let pts := {v : I → L | ∃ (Q : A.pointsOver L)
      (h : inChart (Q.toMul.left ≫ f) j),
      ∀ k, v k = affineCoord (Q.toMul.left ≫ f) j h k}
    let C := n7FullChartKernel ((valuationSubring p L).subtype.comp (n7_integer_map M)) pts
    let B := Γ(A.variety.left,V)
    let hV : IsAffineOpen V := (affine_U K j).preimage f
    let p₁ := pullback.fst (fieldSpecMap K ↥M) A.variety.hom
    let p₂ := pullback.snd (fieldSpecMap K ↥M) A.variety.hom
    let W := p₂ ⁻¹ᵁ V
    let mk := Ideal.Quotient.mk C
    let R := MvPolynomial I O ⧸ C
    let t := mk (MvPolynomial.C π)
    let T := Localization.Away t
    let loc := algebraMap R T
    let H := JPGeoSatIdeal t (Ideal.span (Set.range (fun _ : Unit => mk (MvPolynomial.X i))))
    let H' := H.map loc
    let D := Ideal.span ({d i} : Set B)
    let q := p₂ ∣_ V
    let u := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk H'))
    let z := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk D)) ≫ hV.isoSpec.inv
    ∃ (β : Spec (.of T) ≅ W.toScheme)
      (arrow : Spec (.of (T ⧸ H')) ⟶ Spec (.of (B ⧸ D))),
      IsClosedImmersion u ∧ IsClosedImmersion (u ≫ β.hom) ∧ IsClosedImmersion z ∧
      (u ≫ β.hom) ≫ q = arrow ≫ z ∧ IsPullback (u ≫ β.hom) arrow q z ∧
      ∀ (P : A.pointsOver L) (_tors : ∃ k : ℕ, 0 < k ∧ k • P = 0) (hj : inChart (P.toMul.left ≫ f) j)
        (a : I → valuationSubring p L),
        (∀ k, (a k : L) = affineCoord (P.toMul.left ≫ f) j hj k) →
        ∀ G : R →+* valuationSubring p L,
          G.comp mk = n7_chart_map (n7_integer_map M) a →
          G.comp (algebraMap ↥O R) = n7_integer_map M →
          let liftAt := fun (ε : ℝ) (hε : 0 < ε) =>
            let E := Q484.Local.reductionIdeal (valuationSubring p L)
              (fun b => b.property) (local_norm p L).2.1 ε hε
            N7SchemeLift H ((Ideal.Quotient.mk E).comp G)
              ((Ideal.Quotient.mk E).comp (n7_integer_map M))
          ∃! g : T →+* L, g.comp loc = (valuationSubring p L).subtype.comp G ∧
            (∀ g' : T →+* L, g'.comp loc = (valuationSubring p L).subtype.comp G → g' = g) ∧
            let x := Spec.map (CommRingCat.ofHom g)
            let point := x ≫ β.hom ≫ W.ι
            point ≫ p₁ = fieldSpecMap ↥M L ∧ point ≫ p₂ = P.toMul.left ∧
            (liftAt (ρ^m) (pow_pos (norm_pos_iff.mpr (n7_integer_small M π hirr).1) m) ↔
              ∃! y : Spec (.of L) ⟶ Spec (.of (B ⧸ D)), y ≫ z = (x ≫ β.hom) ≫ q) ∧
            ∀ y : Spec (.of L) ⟶ Spec (.of (B ⧸ D)), y ≫ z = (x ≫ β.hom) ≫ q →
              (∃! b : Spec (.of L) ⟶ Spec (.of (T ⧸ H')), b ≫ u = x ∧ b ≫ arrow = y) ∧
              N7SchemeLift H G (n7_integer_map M) ∧
              ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 → liftAt ε hε := by
  classical
  intro ρ
  have hp : 0 < ρ := norm_pos_iff.mpr (n7_integer_small M π hirr).1
  have hs : ρ ≤ 1 := (n7_integer_small M π hirr).2.le
  obtain ⟨N,r,rad⟩ := n7IntrinsicFullRadius M π hirr A f hproj i
  let points := fun j : I => {v : I → L | ∃ (Q : A.pointsOver L)
    (h : inChart (Q.toMul.left ≫ f) j),
    ∀ k, v k = affineCoord (Q.toMul.left ≫ f) j h k}
  let ker := fun j => n7FullChartKernel
    ((valuationSubring p L).subtype.comp (n7_integer_map M)) (points j)
  let ringAt := fun j => MvPolynomial I (n7_integer_ring M) ⧸ ker j
  let valid := fun (j : I) (P : A.pointsOver L) =>
    (∃ k : ℕ, 0 < k ∧ k • P = 0) ∧
    ∃ (hj : inChart (P.toMul.left ≫ f) j) (a : I → valuationSubring p L)
      (G : ringAt j →+* valuationSubring p L),
      (∀ k, (a k : L) = affineCoord (P.toMul.left ≫ f) j hj k) ∧
      G.comp (Ideal.Quotient.mk (ker j)) = n7_chart_map (n7_integer_map M) a ∧
      G.comp (algebraMap (n7_integer_ring M) (ringAt j)) = n7_integer_map M
  have separate (j : I) (P : ℕ → A.pointsOver L) (hv : ∀ n, valid j (P n))
      (small : ∀ m : ℕ, 1 ≤ m → ∀ᶠ n in atTop, r (P n) < ρ^m) :
      ∀ᶠ n in atTop, ¬ inChart ((P n).toMul.left ≫ f) i := by
    choose hj a G facts using fun n => (hv n).2
    have flat := n7FullChartFlat M π hirr A f hproj j i
    refine sep p L dense K M π hirr A I f hproj i j flat.1 flat.2.1 flat.2.2.1
      P (fun n => (hv n).1) hj a (fun n => (facts n).1) G
      (fun n => (facts n).2.1) (fun n => (facts n).2.2) ?_
    intro k hk
    filter_upwards [small k hk] with n hn
    obtain ⟨v,hv'⟩ := normalized_exists ((P n).toMul.left ≫ f)
    obtain ⟨_,_,_,_,_,_,_,crit⟩ :=
      rad (P n) v hv' j (hj n) (a n) (facts n).1 (G n) (facts n).2.1
    exact (crit (ρ^k) (pow_pos hp k) (pow_le_one₀ hp.le hs)).1.mpr hn
  obtain ⟨m,hm,uniform⟩ := n7UniformBridgeLevel valid
    (fun P => inChart (P.toMul.left ≫ f) i) r ρ hp hs separate
  refine ⟨m,hm,?_⟩
  intro j O V d pts C B hV p₁ p₂ W mk R t T loc H H' D q u z
  obtain ⟨β,arrow,hu,hβ,hz,comm,pb,original⟩ :=
    n7OriginalHyperplaneLift M π hirr A f hproj j i
  letI : IsClosedImmersion z := hz
  refine ⟨β,arrow,hu,hβ,hz,comm,pb,?_⟩
  intro P tors hj a ha G hG base liftAt
  obtain ⟨g,⟨hg,uniq,h₁,h₂,scheme,zero,factor,_,compat⟩,_⟩ := original P hj a ha G hG
  obtain ⟨v,hv⟩ := normalized_exists (P.toMul.left ≫ f)
  obtain ⟨_,_,_,_,_,_,vanish,crit⟩ := rad P v hv j hj a ha G hG
  have good : valid j P := ⟨tors,hj,a,G,ha,hG,base⟩
  refine ⟨g,⟨hg,uniq,?_⟩,fun g' hg' => uniq g' hg'.1⟩
  intro x point
  refine ⟨h₁,h₂,?_,?_⟩
  · refine Iff.trans (crit (ρ^m) (pow_pos hp m) (pow_le_one₀ hp.le hs)).1 ?_
    refine Iff.trans ?_ factor
    exact ⟨uniform j P good,fun h => (vanish.mpr h).trans_lt (pow_pos hp m)⟩
  · intro y hy
    have off := factor.mpr ⟨y,hy,fun y' hy' => (cancel_mono z).mp (hy'.trans hy.symm)⟩
    exact ⟨compat y hy,scheme.mpr (zero.mpr off),fun ε hε le =>
      (crit ε hε le).1.mpr ((vanish.mpr off).trans_lt hε)⟩

#print axioms n7UniformSchemeCriterion
end
end Q484.PackSeven

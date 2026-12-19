import Q484.HeightFull.MarkedArchClassical
import Q484.HeightFull.MarkedComplexEmbed
import Q484.HeightFull.VectorCubicEquiv
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Main Q484.Curve WeierstrassCurve.Projective Q484.Height
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
variable {L : Type} [Field L] [Algebra L ℂ] {A : AbelianVariety L}

theorem markedArchProjectedSome (e : A.variety.left ⟶ space (Fin 3) L)
    {W : WeierstrassCurve.Affine ℂ} [W.IsElliptic] (u : A.pointsOver ℂ ≃+ W.Point)
    (rep : ∀ y : A.pointsOver ℂ, ∃ P : ellipticTriple W, tripleToAffine W P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    (v : A.pointsOver ℂ) (x y : ℂ) (hv : v.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U L 2)
    (hh : pivotRatios e 2 v hv = ![x,y,1]) : ∃ h, u v = .some x y h := by
  obtain ⟨P,hp,i,hi,coord⟩ := rep v
  have hc (j : Fin 3) : affineCoord (v.toMul.left ≫ e) 2 hv j = ![x,y,1] j :=
    (chartEval e 2 v.toMul hv j).symm.trans (congrFun hh j)
  have he (j : Fin 3) : P.val j = P.val 2 * ![x,y,1] j := by
    rw [coord j,coord 2,affineCoord_mul (v.toMul.left ≫ e) i 2 hi hv j,hc,mul_assoc]
  have hn : P.val 2 ≠ 0 := by
    intro hz
    apply P.property.1
    funext j
    rw [he j,hz,zero_mul]
    rfl
  have hd (j : Fin 3) : P.val j / P.val 2 = ![x,y,1] j := by
    rw [he j,mul_div_cancel_left₀ _ hn]
  change Point.toAffine W P.val = _ at hp
  rw [Point.toAffine_of_Z_ne_zero ((ellipticTriple_iff W _).mpr P.property) hn] at hp
  cases eq : u v with
  | zero => rw [eq] at hp; contradiction
  | some a b h =>
    rw [eq,WeierstrassCurve.Affine.Point.some.injEq] at hp
    have ha : a = x := hp.1.symm.trans (hd 0)
    have hb : b = y := hp.2.symm.trans (hd 1)
    subst a b
    exact ⟨h,rfl⟩

private theorem transportSome {D H : WeierstrassCurve.Affine ℂ} (eq : D = H)
    (x y : ℂ) (h : D.Nonsingular x y) :
    ∃ k, markedTransport eq (.some x y h) = .some x y k := by
  subst H
  exact ⟨h,rfl⟩

variable [NumberField L]
theorem markedArchProjected (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (c g₂ g₃ : L) (data : MarkedArchClassical E e s c g₂)
    [(((markedShort g₂ g₃).baseChange L).baseChange ℂ).IsElliptic]
    (u : A.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange L).baseChange ℂ).Point)
    (rep : ∀ y : A.pointsOver ℂ,
      ∃ P : ellipticTriple (((markedShort g₂ g₃).baseChange L).baseChange ℂ),
      tripleToAffine (((markedShort g₂ g₃).baseChange L).baseChange ℂ) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i hi j) :
    let proj := (markedTransport (markedComplexCurve (F:=L) g₂ g₃)).toAddMonoidHom.comp
      (u.toAddMonoidHom.comp data.projC)
    ∀ z, data.S z ≠ 0 → ∃ h, proj z = .some (data.X z) (data.Y z/2) h := by
  intro proj z hz
  obtain ⟨hv,hh⟩ := data.chart z (mt (data.hz z).mpr hz)
  obtain ⟨h,he⟩ := markedArchProjectedSome e u rep (data.projC z) (data.X z) (data.Y z/2) hv hh
  change ∃ k, markedTransport (markedComplexCurve (F:=L) g₂ g₃) (u (data.projC z)) =
    .some (data.X z) (data.Y z/2) k
  rw [he]
  exact transportSome _ _ _ h
#print axioms markedArchProjected
end Q484.HeightFull

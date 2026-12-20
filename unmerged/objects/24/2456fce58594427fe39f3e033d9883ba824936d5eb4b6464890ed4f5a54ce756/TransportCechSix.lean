import Q484.CrystalFull.TransportCrystalArrow
namespace Q484.CrystalFull
open Q484.Crystal CategoryTheory
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
noncomputable section
variable {C S : Type 1} [Category.{0} C] [Category.{0} S]

def cechLiftRows {D : Type} [CommRing D] (A B : WeierstrassCurve D)
    [A.IsElliptic] [B.IsElliptic] (x : transportCechH1 B →ₗ[D] transportCechH1 A) :=
  traceTransportRowMatrix ((traceTransportBasis A).equiv.symm.toLinearMap.comp
    (x.comp (traceTransportBasis B).equiv.toLinearMap))

theorem cechLiftRows_natural {D : Type} [CommRing D] (F : Cᵒᵖ ⥤ ModuleCat.{0} D)
    {a b : C} (f : a ⟶ b) (A B : WeierstrassCurve D) [A.IsElliptic] [B.IsElliptic]
    (α : F.obj (.op a) ≃ₗ[D] transportCechH1 A) (β : F.obj (.op b) ≃ₗ[D] transportCechH1 B)
    (x : transportCechH1 B →ₗ[D] transportCechH1 A)
    (natural : ∀ v, α ((F.map f.op).hom v) = x (β v)) :
    arrowCrysMatrix F (crystalArrowBasis F A α) (crystalArrowBasis F B β) f =
      cechLiftRows A B x := by
  unfold arrowCrysMatrix cechLiftRows
  apply congrArg traceTransportRowMatrix
  apply LinearMap.ext
  intro v
  change (traceTransportBasis A).equiv.symm
    (α ((F.map f.op).hom (β.symm ((traceTransportBasis B).equiv v)))) =
    (traceTransportBasis A).equiv.symm (x ((traceTransportBasis B).equiv v))
  rw [natural,β.apply_symm_apply]

variable {R : Type} [CommRing R] {p r : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
    [IsAdicComplete (Ideal.span {(p:R)}) R]
    {A B D E W Z : WeierstrassCurve R}
    [A.IsElliptic] [B.IsElliptic] [D.IsElliptic] [E.IsElliptic] [W.IsElliptic] [Z.IsElliptic]
local notation "J" => Ideal.span {(p:R)}
theorem transportCechSix
    (ha : TraceFrobRelated p r A W) (hb : TraceFrobRelated p r B W)
    (hd : TraceFrobRelated p r D Z) (he : TraceFrobRelated p r E Z)
    (hv : ¬ IsUnit (p:R)) (n : ℕ) (X Y : Matrix (Fin 2) (Fin 2) R)
    (red : C ⥤ S) (base : S ⥤ C) (fr : 𝟭 C ⟶ red ⋙ base)
    {a b d e : C} {w z : S}
    (i : red.obj a ≅ w) (j : red.obj b ≅ w) (k : red.obj d ≅ z) (l : red.obj e ≅ z)
    (f : a ⟶ d) (g : b ⟶ e) (h : w ⟶ z)
    (hf : red.map f ≫ k.hom = i.hom ≫ h) (hg : red.map g ≫ l.hom = j.hom ≫ h) :
    let π := Ideal.Quotient.mk (J^(n+1))
    ∀ (F : Cᵒᵖ ⥤ ModuleCat.{0} (R ⧸ J^(n+1)))
      (α : F.obj (.op a) ≃ₗ[R ⧸ J^(n+1)] transportCechH1 (A.map π))
      (β : F.obj (.op b) ≃ₗ[R ⧸ J^(n+1)] transportCechH1 (B.map π))
      (δ : F.obj (.op d) ≃ₗ[R ⧸ J^(n+1)] transportCechH1 (D.map π))
      (ε : F.obj (.op e) ≃ₗ[R ⧸ J^(n+1)] transportCechH1 (E.map π))
      (μ : F.obj (.op (base.obj w)) ≃ₗ[R ⧸ J^(n+1)] transportCechH1 (W.map π))
      (ν : F.obj (.op (base.obj z)) ≃ₗ[R ⧸ J^(n+1)] transportCechH1 (Z.map π))
      (Pa : TraceFrobAction (traceTransportPadicPD p (R ⧸ J^(n+1))) (p^(n+1))
        (A.map π) (W.map π) (p^r))
      (Pb : TraceFrobAction (traceTransportPadicPD p (R ⧸ J^(n+1))) (p^(n+1))
        (B.map π) (W.map π) (p^r))
      (Pd : TraceFrobAction (traceTransportPadicPD p (R ⧸ J^(n+1))) (p^(n+1))
        (D.map π) (Z.map π) (p^r))
      (Pe : TraceFrobAction (traceTransportPadicPD p (R ⧸ J^(n+1))) (p^(n+1))
        (E.map π) (Z.map π) (p^r))
      (x : transportCechH1 (D.map π) →ₗ[R ⧸ J^(n+1)] transportCechH1 (A.map π))
      (y : transportCechH1 (E.map π) →ₗ[R ⧸ J^(n+1)] transportCechH1 (B.map π)),
      (∀ v, α ((F.map (fr.app a ≫ base.map i.hom).op).hom v) =
        Pa.cover.homologyMap Pa.start Pa.stop (μ v)) →
      (∀ v, β ((F.map (fr.app b ≫ base.map j.hom).op).hom v) =
        Pb.cover.homologyMap Pb.start Pb.stop (μ v)) →
      (∀ v, δ ((F.map (fr.app d ≫ base.map k.hom).op).hom v) =
        Pd.cover.homologyMap Pd.start Pd.stop (ν v)) →
      (∀ v, ε ((F.map (fr.app e ≫ base.map l.hom).op).hom v) =
        Pe.cover.homologyMap Pe.start Pe.stop (ν v)) →
      (∀ v, α ((F.map f.op).hom v) = x (δ v)) →
      (∀ v, β ((F.map g.op).hom v) = y (ε v)) →
      cechLiftRows (A.map π) (D.map π) x = X.map π →
      cechLiftRows (B.map π) (E.map π) y = Y.map π →
      TransportArrowCrys ((ha.matrix hv).map π) ((hb.matrix hv).map π)
        ((hd.matrix hv).map π) ((he.matrix hv).map π) (X.map π) (Y.map π) := by
  intro π F α β δ ε μ ν Pa Pb Pd Pe x y na nb nd ne nx ny rx ry
  exact TransportArrowCrys.mk red base fr F i j k l f g h hf hg
    (crystalArrowBasis F (A.map π) α) (crystalArrowBasis F (B.map π) β)
    (crystalArrowBasis F (D.map π) δ) (crystalArrowBasis F (E.map π) ε)
    (crystalArrowBasis F (W.map π) μ) (crystalArrowBasis F (Z.map π) ν)
    (crystalArrowReduction ha hv n F (fr.app a ≫ base.map i.hom) α μ _ Pa na)
    (crystalArrowReduction hb hv n F (fr.app b ≫ base.map j.hom) β μ _ Pb nb)
    (crystalArrowReduction hd hv n F (fr.app d ≫ base.map k.hom) δ ν _ Pd nd)
    (crystalArrowReduction he hv n F (fr.app e ≫ base.map l.hom) ε ν _ Pe ne)
    ((cechLiftRows_natural F f (A.map π) (D.map π) α δ x nx).trans rx)
    ((cechLiftRows_natural F g (B.map π) (E.map π) β ε y ny).trans ry)
#print axioms transportCechSix
end
end Q484.CrystalFull

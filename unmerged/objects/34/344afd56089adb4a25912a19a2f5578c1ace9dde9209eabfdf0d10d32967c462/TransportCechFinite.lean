import Q484.CrystalFull.TransportCechSix
import Q484.CrystalFull.TransportFiniteFunctor
namespace Q484.CrystalFull
open Q484.Crystal CategoryTheory IsLocalRing Filter
set_option maxHeartbeats 15000000
set_option maxRecDepth 21000
set_option synthInstance.maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
noncomputable section
inductive TransportCechCertificate {R : Type} [CommRing R] (p r : ℕ) [Fact p.Prime] [Algebra ℤ_[p] R]
    (A B D E W Z : WeierstrassCurve R)
    [A.IsElliptic] [B.IsElliptic] [D.IsElliptic] [E.IsElliptic] [W.IsElliptic] [Z.IsElliptic]
    (n : ℕ) (X Y : Matrix (Fin 2) (Fin 2) R) : Prop where
  | mk {C S : Type 1} [Category.{0} C] [Category.{0} S]
    (red : C ⥤ S) (base : S ⥤ C) (fr : 𝟭 C ⟶ red ⋙ base)
    {a b d e : C} {w z : S}
    (i : red.obj a ≅ w) (j : red.obj b ≅ w) (k : red.obj d ≅ z) (l : red.obj e ≅ z)
    (f : a ⟶ d) (g : b ⟶ e) (h : w ⟶ z)
    (hf : red.map f ≫ k.hom = i.hom ≫ h) (hg : red.map g ≫ l.hom = j.hom ≫ h)
    (F : Cᵒᵖ ⥤ ModuleCat.{0} (R ⧸ (Ideal.span {(p:R)})^(n+1)))
      (α : F.obj (.op a) ≃ₗ[R ⧸ (Ideal.span {(p:R)})^(n+1)] transportCechH1 (A.map (Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1)))))
      (β : F.obj (.op b) ≃ₗ[R ⧸ (Ideal.span {(p:R)})^(n+1)] transportCechH1 (B.map (Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1)))))
      (δ : F.obj (.op d) ≃ₗ[R ⧸ (Ideal.span {(p:R)})^(n+1)] transportCechH1 (D.map (Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1)))))
      (ε : F.obj (.op e) ≃ₗ[R ⧸ (Ideal.span {(p:R)})^(n+1)] transportCechH1 (E.map (Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1)))))
      (μ : F.obj (.op (base.obj w)) ≃ₗ[R ⧸ (Ideal.span {(p:R)})^(n+1)] transportCechH1 (W.map (Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1)))))
      (ν : F.obj (.op (base.obj z)) ≃ₗ[R ⧸ (Ideal.span {(p:R)})^(n+1)] transportCechH1 (Z.map (Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1)))))
      (Pa : TraceFrobAction (traceTransportPadicPD p (R ⧸ (Ideal.span {(p:R)})^(n+1))) (p^(n+1))
        (A.map (Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1)))) (W.map (Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1)))) (p^r))
      (Pb : TraceFrobAction (traceTransportPadicPD p (R ⧸ (Ideal.span {(p:R)})^(n+1))) (p^(n+1))
        (B.map (Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1)))) (W.map (Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1)))) (p^r))
      (Pd : TraceFrobAction (traceTransportPadicPD p (R ⧸ (Ideal.span {(p:R)})^(n+1))) (p^(n+1))
        (D.map (Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1)))) (Z.map (Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1)))) (p^r))
      (Pe : TraceFrobAction (traceTransportPadicPD p (R ⧸ (Ideal.span {(p:R)})^(n+1))) (p^(n+1))
        (E.map (Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1)))) (Z.map (Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1)))) (p^r))
      (x : transportCechH1 (D.map (Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1)))) →ₗ[R ⧸ (Ideal.span {(p:R)})^(n+1)] transportCechH1 (A.map (Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1)))))
      (y : transportCechH1 (E.map (Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1)))) →ₗ[R ⧸ (Ideal.span {(p:R)})^(n+1)] transportCechH1 (B.map (Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1))))) :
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
      cechLiftRows (A.map (Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1)))) (D.map (Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1)))) x = X.map (Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1))) →
      cechLiftRows (B.map (Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1)))) (E.map (Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1)))) y = Y.map (Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1))) →
      TransportCechCertificate p r A B D E W Z n X Y

section
variable {R : Type} [CommRing R] {p r : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
    [IsAdicComplete (Ideal.span {(p:R)}) R]
    {A B D E W Z : WeierstrassCurve R}
    [A.IsElliptic] [B.IsElliptic] [D.IsElliptic] [E.IsElliptic] [W.IsElliptic] [Z.IsElliptic]
local notation "J" => Ideal.span {(p:R)}
theorem TransportCechCertificate.realize {n : ℕ} {X Y : Matrix (Fin 2) (Fin 2) R}
    (cert : TransportCechCertificate p r A B D E W Z n X Y)
    (ha : TraceFrobRelated p r A W) (hb : TraceFrobRelated p r B W)
    (hd : TraceFrobRelated p r D Z) (he : TraceFrobRelated p r E Z)
    (hv : ¬ IsUnit (p:R)) :
    let π := Ideal.Quotient.mk (J^(n+1))
    TransportArrowCrys ((ha.matrix hv).map π) ((hb.matrix hv).map π)
      ((hd.matrix hv).map π) ((he.matrix hv).map π) (X.map π) (Y.map π) := by
  cases cert with
  | mk red base fr i j k l f g h hf hg F α β δ ε μ ν Pa Pb Pd Pe x y na nb nd ne nx ny rx ry =>
    exact transportCechSix ha hb hd he hv n X Y red base fr i j k l f g h hf hg F α β δ ε μ ν
      Pa Pb Pd Pe x y na nb nd ne nx ny rx ry
end
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
set_option quotPrecheck false
local notation "Ball" => traceTransportBall K
local notation "emb" => (traceTransportBall K).subtype
theorem transportCechFinite (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K]
    (A B C D : WeierstrassCurve Ball) [A.IsElliptic] [B.IsElliptic] [C.IsElliptic] [D.IsElliptic]
    (ab : B.map (residue _) = A.map (residue _)) (cd : D.map (residue _) = C.map (residue _)) :
    letI := transport_ball_algebra p K
    letI := transportFiniteComplete (K:=K) p
    ∃ (r : ℕ), Nat.card (ResidueField Ball) = p^r ∧
    ∃ (hball : ¬ IsUnit (p:Ball)) (W Z : WeierstrassCurve Ball)
      (_ : W.IsElliptic) (_ : Z.IsElliptic),
      W.map (residue _) = A.map (residue _) ∧ Z.map (residue _) = C.map (residue _) ∧
    ∃ S T, TransportLineIntrinsic A B S ∧ TransportLineIntrinsic C D T ∧
      (S⁻¹).det = 1 ∧ (T⁻¹).det = 1 ∧
      (∀ X, CrystalShortCompare p r A B W X ↔ X = S⁻¹) ∧
      (∀ Y, CrystalShortCompare p r C D Z Y ↔ Y = T⁻¹) ∧
    ∀ X Y : Matrix (Fin 2) (Fin 2) Ball,
    (∀ᶠ m : ℕ in atTop, ∀ n : ℕ, TransportCechCertificate p (r*m) A B C D W Z n X Y) →
    traceGauge (transportShortEntry D) * Y.map emb * traceGauge (-transportShortEntry B) * S =
      T * (traceGauge (transportShortEntry C) * X.map emb * traceGauge (-transportShortEntry A)) := by
  letI := transport_ball_algebra p K
  letI := transportFiniteComplete (K:=K) p
  obtain ⟨r,card,hball,W,Z,hW,hZ,hw,hz,S,T,hs,ht,ds,dt,cs,ct,funct⟩ :=
    transportFiniteFunctor p A B C D ab cd
  refine ⟨r,card,hball,W,Z,hW,hZ,hw,hz,S,T,hs,ht,ds,dt,cs,ct,?_⟩
  intro X Y cert
  apply funct X Y
  filter_upwards [cert] with m hm
  intro l j k t n
  exact (hm n).realize l j k t hball
#print axioms transportCechFinite
end
end Q484.CrystalFull

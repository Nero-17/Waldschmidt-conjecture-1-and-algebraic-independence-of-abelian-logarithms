import Q484.JointCrystal.Entry75DeuringAt

namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull IsLocalRing MvPolynomial
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def entry75ModelChart {K : Type} [Field K] [DecidableEq K]
    (B : ValuationSubring K) [DecidableEq (ResidueField B)]
    (W : WeierstrassCurve B)
    (E : WeierstrassCurve K) [E.IsElliptic]
    (D : WeierstrassCurve (ResidueField B)) [D.IsElliptic]
    (α : AddMonoid.End E.toAffine.Point) (β : AddMonoid.End D.toAffine.Point) : Prop :=
  ∃ (P : MvPolynomial Bool B) (t : D.toAffine.Point), t ≠ 0 ∧
    eval (affineCoords D.toAffine t) (MvPolynomial.map (residue B) P) ≠ 0 ∧
    let d := aeval (traceRingCoords W.toAffine) P
    let A := Localization.Away d
    let S := fun j : Bool => if j then pdLocY W.toAffine A else pdLocX W.toAffine A
    ∃ Z : Bool → A, TraceChartAction (B := ↥B) B.toSubring.subtype S Z E E α ∧
      TraceChartAction (residue B) S Z D D β

def entry75DeuringGeometry (K : Type) [Field K] [DecidableEq K]
    {L : Type} [Field L] [DecidableEq L] (p : ℕ) (Y : WeierstrassCurve L)
    [Y.IsElliptic] (a : AddMonoid.End Y.toAffine.Point) : Prop :=
  ∃ B : ValuationSubring K, CharP (ResidueField B) p ∧ ∃ d : DecidableEq (ResidueField B),
    letI := d
    ∃ (σ : L ≃+* ResidueField B) (W : WeierstrassCurve B)
      (E : WeierstrassCurve K) (D : WeierstrassCurve (ResidueField B))
      (_ : W.IsElliptic) (he : E.IsElliptic) (hd : D.IsElliptic),
      letI := he
      letI := hd
      W.map B.toSubring.subtype = E ∧ W.map (residue B) = D ∧
      ∃ (α : AddMonoid.End E.toAffine.Point) (β : AddMonoid.End D.toAffine.Point)
        (v : WeierstrassCurve.VariableChange (ResidueField B)) (eq : Y.map σ.toRingHom = v • D),
        entry75ModelChart B W E D α β ∧
        ∀ x, traceChangePoint D v (β x) =
          entry75ResiduePoints σ Y (v • D) eq (a ((entry75ResiduePoints σ Y (v • D) eq).symm
            (traceChangePoint D v x)))

theorem entry75DeuringChart {K k L : Type} [Field K] [IsAlgClosed K] [DecidableEq K]
    [Field k] [Field L] [DecidableEq L] (p : ℕ)
    (V : WeierstrassCurve k) (T : Bool × Bool → MvPolynomial Bool k)
    (i : k →+* L) (Y : WeierstrassCurve L) [Y.IsElliptic]
    (a : AddMonoid.End Y.toAffine.Point)
    (hV : V.map i = Y) (graph : represents Y (MvPolynomial.map i ∘ T) a)
    (geometry : entry75DeuringGeometry K p Y a) : AtSomePlace (K := K) p V T := by
  obtain ⟨B,hp,dec,σ,W,E,D,hw,he,hd,hE,hD,α,β,v,eq,chart,ident⟩ := geometry
  letI := dec
  letI := hw
  letI := he
  letI := hd
  obtain ⟨P,t,ht,hP,Z,gen,spec⟩ := chart
  let d := aeval (traceRingCoords W.toAffine) P
  let A := Localization.Away d
  let S := fun j : Bool => if j then pdLocY W.toAffine A else pdLocX W.toAffine A
  obtain ⟨U,g,s⟩ := graph_of_model_chart B W.toAffine d A S Z rfl rfl E D hE.symm hD.symm
    α β P rfl t ht hP gen spec
  exact entry75DeuringAt p V T i Y a hV graph B σ W E D hE hD α β U g s v eq ident

#print axioms entry75DeuringChart
end Q484.JointCrystal

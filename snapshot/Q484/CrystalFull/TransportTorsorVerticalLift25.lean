import Q484.CrystalFull.TransportTorsorVerticalChords25
import Q484.CrystalFull.TransportTorsorVerticalIntegral25

namespace Q484.Crystal
open Q484.CrystalFull WeierstrassCurve.Affine MvPolynomial
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency true

theorem transport_torsor_vertical_lift25 {O K k : Type*} [CommRing O] [IsDomain O]
    [Field K] [DecidableEq K] [Infinite K] [IsAlgClosed K] [Field k] [IsAlgClosed k]
    [Algebra O K] [IsFractionRing O K]
    {E T : WeierstrassCurve K} [E.IsElliptic] [T.IsElliptic]
    [DecidableEq E.toAffine.FunctionField] [DecidableEq T.toAffine.FunctionField]
    [Algebra O E.toAffine.FunctionField]
    (tower : ∀ d : O, algebraMap O E.toAffine.FunctionField d =
      algebraMap K E.toAffine.FunctionField (algebraMap O K d))
    (A : TraceAtlas E.toAffine) (B : TraceAtlas T.toAffine)
    (φ : E.toAffine.Point →+ T.toAffine.Point) [Finite φ.ker]
    (pull : T.toAffine.FunctionField →ₐ[K] E.toAffine.FunctionField)
    (hp : tracePullEval A φ pull) (Q : E.toAffine.Point) (hq : -φ Q ≠ 0)
    (num den : Bool → MvPolynomial Bool O)
    (formula : ∀ b, pull (traceFormulaCoords T.toAffine b) =
      aeval (traceFormulaCoords E.toAffine) (MvPolynomial.map (algebraMap O K) (num b)) /
      aeval (traceFormulaCoords E.toAffine) (MvPolynomial.map (algebraMap O K) (den b)))
    (ρ : O →+* k) (sur : Function.Surjective ρ)
    (rank : ∀ d : O, d ≠ 0 → ∀ e : O, ρ e = 0 → ∃ h : ℕ, d ∣ e^h)
    (W V : WeierstrassCurve O) (he : W.map (algebraMap O K) = E)
    (ht : V.map (algebraMap O K) = T)
    (c l : O) (Y : Bool → k) (m n o : k) (distinct : n ≠ o)
    (unit : ∀ h, eval Y (MvPolynomial.map ρ (den h)) ≠ 0)
    (mx : m = eval Y (MvPolynomial.map ρ (num false)) / eval Y (MvPolynomial.map ρ (den false)))
    (my : n = eval Y (MvPolynomial.map ρ (num true)) / eval Y (MvPolynomial.map ρ (den true)))
    (srcLift : ∀ b, ∃ d : O, algebraMap O K d = affineCoords E.toAffine Q b ∧ ρ d = Y b)
    (tgtLift : ∀ b : Bool, ∃ d : O, algebraMap O K d = affineCoords T.toAffine (-φ Q) b ∧
      ρ d = if b then o else m) :
    let x := traceGenericX E.toAffine
    let y := traceGenericY E.toAffine - algebraMap O E.toAffine.FunctionField c
    let p := pull (traceGenericX T.toAffine)
    let q := pull (traceGenericY T.toAffine) - algebraMap O E.toAffine.FunctionField l
    let S := Algebra.adjoin O ({x/y,y⁻¹} : Set E.toAffine.FunctionField)
    let L := Algebra.adjoin K ({x/y,y⁻¹} : Set E.toAffine.FunctionField)
    (∃ v : L, (1+v.val*y⁻¹)*(p/q) ∈ L ∧ (1+v.val*y⁻¹)*q⁻¹ ∈ L) →
    ∃ v : S, (1+v.val*y⁻¹)*(p/q) ∈ S ∧ (1+v.val*y⁻¹)*q⁻¹ ∈ S := by
  intro x y p q S L h
  obtain ⟨src,hn,first,last,tx,ty⟩ := transport_torsor_vertical_chords25
    (algebraMap O K) tower A B φ pull hp Q hq (algebraMap O K c) num den formula
  rw [← tower c] at hn
  have lift (a : K) (b : k) (h : ∃ d : O, algebraMap O K d = a ∧ ρ d = b) :
      ∃ d : O, algebraMap O E.toAffine.FunctionField d =
        algebraMap K E.toAffine.FunctionField a ∧ ρ d = b := by
    obtain ⟨d,rfl,rfl⟩ := h
    exact ⟨d,tower d,rfl⟩
  refine transport_vertical_integral25 tower ρ
    (E.map (algebraMap K E.toAffine.FunctionField)) (T.map (algebraMap K E.toAffine.FunctionField))
    (W.map ρ) (V.map ρ) x (traceGenericY E.toAffine) (algebraMap O E.toAffine.FunctionField c)
    _ _ _ _ _ _ _ _ p (pull (traceGenericY T.toAffine)) (algebraMap O E.toAffine.FunctionField l)
    (Y false) (Y true) m n o (ρ c) (ρ l) src hn first last distinct num den
    (fun b => A.τ Q (traceFormulaCoords E.toAffine b)) Y rfl rfl rfl rfl unit tx ty mx my sur rank
    ⟨c,rfl,rfl⟩ ⟨l,rfl,rfl⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (lift _ _ (srcLift false)) (lift _ _ (srcLift true))
    (lift _ _ (tgtLift false)) (lift _ _ (tgtLift true)) h
  · exact ⟨W.a₁, (tower _).trans (congrArg (algebraMap K E.toAffine.FunctionField)
      (congrArg WeierstrassCurve.a₁ he)), rfl⟩
  · exact ⟨W.a₂, (tower _).trans (congrArg (algebraMap K E.toAffine.FunctionField)
      (congrArg WeierstrassCurve.a₂ he)), rfl⟩
  · exact ⟨W.a₃, (tower _).trans (congrArg (algebraMap K E.toAffine.FunctionField)
      (congrArg WeierstrassCurve.a₃ he)), rfl⟩
  · exact ⟨W.a₄, (tower _).trans (congrArg (algebraMap K E.toAffine.FunctionField)
      (congrArg WeierstrassCurve.a₄ he)), rfl⟩
  · exact ⟨W.a₆, (tower _).trans (congrArg (algebraMap K E.toAffine.FunctionField)
      (congrArg WeierstrassCurve.a₆ he)), rfl⟩
  · exact ⟨V.a₁, (tower _).trans (congrArg (algebraMap K E.toAffine.FunctionField)
      (congrArg WeierstrassCurve.a₁ ht)), rfl⟩
  · exact ⟨V.a₂, (tower _).trans (congrArg (algebraMap K E.toAffine.FunctionField)
      (congrArg WeierstrassCurve.a₂ ht)), rfl⟩
  · exact ⟨V.a₃, (tower _).trans (congrArg (algebraMap K E.toAffine.FunctionField)
      (congrArg WeierstrassCurve.a₃ ht)), rfl⟩

#print axioms transport_torsor_vertical_lift25
end Q484.Crystal

import Q484.Katz.Entry77FullSectionsEnds
import Q484.JointCrystal.Entry75ShortBaseChange
namespace Q484.Katz
open Q484.HeightFull Q484.CrystalFull Q484.JointCrystal
variable {L F K : Type} [Field L] [CharZero L] [Field F] [Field K] [CharZero K] [Algebra L F]

def Entry77GridShortCoeffs (E : WeierstrassCurve L) (σ : F →+* K) (U : WeierstrassCurve K) : Prop :=
  let W := markedShort (E.c₄/12) (E.c₆/216)
  let V := (W.baseChange F).map σ
  V.a₁ = 0 ∧ V.a₂ = 0 ∧ V.a₃ = 0 ∧ V.a₄ = -U.c₄/48 ∧ V.a₆ = -U.c₆/864

theorem entry77GridShortCoeffs (E : WeierstrassCurve L) (σ : F →+* K) (φ : L →+* K)
    (compat : σ.comp (algebraMap L F) = φ) (U : WeierstrassCurve K) (hU : U = E.map φ) :
    Entry77GridShortCoeffs E σ U := by
  subst U
  unfold Entry77GridShortCoeffs
  intro W V
  have eq (x : L) : σ (algebraMap L F x) = φ x := DFunLike.congr_fun compat x
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact (eq 0).trans (map_zero _)
  · exact (eq 0).trans (map_zero _)
  · exact (eq 0).trans (map_zero _)
  · change σ (algebraMap L F (-(E.c₄/12)/4)) = _
    rw [eq,WeierstrassCurve.map_c₄,map_div₀,map_neg,map_div₀,map_ofNat,map_ofNat]
    ring
  · change σ (algebraMap L F (-(E.c₆/216)/4)) = _
    rw [eq,WeierstrassCurve.map_c₆,map_div₀,map_neg,map_div₀,map_ofNat,map_ofNat]
    ring

theorem entry77GridShortEnds (σ : F →+* K) (φ : L →+* K)
    (compat : σ.comp (algebraMap L F) = φ) (E₀ E₁ : WeierstrassCurve L) (u : L) (hu : u ≠ 0) :
    let W₀ := jetModelFive (jetModelCoeffs E₀) (jetModelSlope E₀ E₁ u)
    let U := W₀.map ((Polynomial.evalRingHom 0).comp (Polynomial.mapRingHom φ))
    let V := W₀.map ((Polynomial.evalRingHom (φ u)).comp (Polynomial.mapRingHom φ))
    Entry77GridShortCoeffs E₀ σ U ∧ Entry77GridShortCoeffs E₁ σ V := by
  intro W₀ U V
  obtain ⟨hU,hV,_⟩ := entry77FullSectionsEnds φ E₀ E₁ u hu
  exact ⟨entry77GridShortCoeffs E₀ σ φ compat U hU,entry77GridShortCoeffs E₁ σ φ compat V hV⟩

theorem entry77GridShortBase (E : WeierstrassCurve L) [E.IsElliptic] [Algebra F K] :
    let W := markedShort (E.c₄/12) (E.c₆/216)
    ((W.baseChange F).baseChange K).IsElliptic := by
  intro W
  letI : W.IsElliptic := entry75ShortElliptic E
  change ((W.map (algebraMap L F)).map (algebraMap F K)).IsElliptic
  infer_instance

#print axioms entry77GridShortEnds
#print axioms entry77GridShortBase
end Q484.Katz

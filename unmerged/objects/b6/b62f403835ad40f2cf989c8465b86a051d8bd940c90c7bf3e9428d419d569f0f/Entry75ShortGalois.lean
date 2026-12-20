import Q484.JointCrystal.Entry75ShortBaseChange
import Q484.Height.WeierstrassAction
import Q484.Height.VectorTorsion
namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull WeierstrassCurve.Affine
noncomputable section
set_option maxHeartbeats 2000000
variable {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (L : Type) [Field L] [CharZero L] [DecidableEq L] [Algebra K L]
local notation "D" => (markedShort (W.c₄/12) (W.c₆/216))

theorem entry75ShortMap (g : L ≃ₐ[K] L) (P : (W.baseChange L).Point) :
    entry75ShortBaseChange W L (Point.map (W' := W) g.toAlgHom P) =
      Point.map (W' := D) g.toAlgHom (entry75ShortBaseChange W L P) := by
  cases P with
  | zero => rfl
  | some x y h =>
    have hb : g (W.baseChange L).b₂ = (W.baseChange L).b₂ := by
      change g (W.map (algebraMap K L)).b₂ = (W.map (algebraMap K L)).b₂
      rw [WeierstrassCurve.map_b₂,g.commutes]
    have h1 : g (W.baseChange L).a₁ = (W.baseChange L).a₁ := g.commutes W.a₁
    have h3 : g (W.baseChange L).a₃ = (W.baseChange L).a₃ := g.commutes W.a₃
    apply (Point.some.injEq ..).mpr
    change g x + (W.baseChange L).b₂ / 12 = g (x + (W.baseChange L).b₂ / 12) ∧
      g y + ((W.baseChange L).a₁ * g x + (W.baseChange L).a₃) / 2 =
        g (y + ((W.baseChange L).a₁ * x + (W.baseChange L).a₃) / 2)
    simp only [map_add,map_div₀,map_mul,map_ofNat,hb,h1,h3,and_self]

theorem entry75ShortGalois :
    letI := weierstrassAction W L
    letI := weierstrassAction D L
    ∀ (g : L ≃ₐ[K] L) (P : (W.baseChange L).Point),
      entry75ShortBaseChange W L (g • P) = g • entry75ShortBaseChange W L P :=
  entry75ShortMap W L

def entry75ShortTorsion (n : ℕ) :
    killedBy n (W.baseChange L).Point ≃+ killedBy n ((D).baseChange L).Point where
  toFun := torsionProjection n (entry75ShortBaseChange W L).toAddMonoidHom
  invFun := torsionProjection n (entry75ShortBaseChange W L).symm.toAddMonoidHom
  left_inv P := Subtype.ext ((entry75ShortBaseChange W L).symm_apply_apply P.val)
  right_inv P := Subtype.ext ((entry75ShortBaseChange W L).apply_symm_apply P.val)
  map_add' P Q := Subtype.ext (map_add (entry75ShortBaseChange W L) P.val Q.val)

theorem entry75ShortTorsionMap (n : ℕ) (g : L ≃ₐ[K] L) (P : killedBy n (W.baseChange L).Point) :
    entry75ShortTorsion W L n (torsionProjection n (Point.map (W' := W) g.toAlgHom) P) =
      torsionProjection n (Point.map (W' := D) g.toAlgHom) (entry75ShortTorsion W L n P) :=
  Subtype.ext (entry75ShortMap W L g P.val)

#print axioms entry75ShortGalois
#print axioms entry75ShortTorsionMap
end
end Q484.JointCrystal

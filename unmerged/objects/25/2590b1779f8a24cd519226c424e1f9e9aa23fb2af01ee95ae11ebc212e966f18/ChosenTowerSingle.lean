import Q484.HeightFull.ChosenTowerRows
import Q484.SignedFull.DirectPsiRawManyEndpoint

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal Q484.Height.MarkedProjection Q484.Mixed
open Q484.Local NumberField IsDedekindDomain
open scoped NumberField Classical
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency true
variable {I J F : Type} [Field F] [CharZero F] {d : ℕ}
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (n : ℕ) (g₂ : F) (t : I → F) (row col : J → I) (e : Fin d ≃ Col I J)

theorem chosenTowerSingleField :
    rawPsiManyField n (fun _ => g₂) t row col e = rawPsiField n g₂ t row col e := by
  funext i j
  rcases j with (_ | (⟨a,r⟩ | ⟨j,s⟩)) | j <;> rfl

variable [Fintype I] {L : PsiAxis I → Type} (axis : Sigma L ≃ J)
theorem chosenTowerSingleCoord (x : ChosenGenerator I J → F) (c : I → F)
    (u : I → Fin 3 → F) (τ : J → Bool → F) :
    rawPsiManyCoord x n (fun _ => g₂) c t row col e u τ axis =
      rawPsiCoord x n g₂ c t row col e u τ axis := by
  funext j k
  unfold rawPsiManyCoord rawPsiCoord
  rw [chosenTowerSingleField]

theorem chosenTowerSingleData [NumberField F] {Base : Type} [Field Base] [NumberField Base]
    [Algebra Base F] {N D : ℕ} [NeZero N] {S : Type} [Fintype S]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})]
    (p : S → MvPolynomial (Unit × P L) F) (c : I → F)
    (ok : (Fin d → ZMod N) → Prop)
    (x : (Fin d → ZMod N) → ChosenGenerator I J → F)
    (u : (Fin d → ZMod N) → I → Fin 3 → F)
    (τ : (Fin d → ZMod N) → J → Bool → F)
    {R H : ℝ} {a : ℕ}
    (data : jetRowCosts q place D (fun s y k (_ : Unit) =>
      if ok y then letterCoeff (p s) (rawPsiManyCoord (x y) n (fun _ => g₂) c t row col e (u y) (τ y) axis) k else 0)
      R a H H H) :
    jetRowCosts q place D (fun s y k (_ : Unit) =>
      if ok y then letterCoeff (p s) (rawPsiCoord (x y) n g₂ c t row col e (u y) (τ y) axis) k else 0)
      R a H H H := by
  simpa only [chosenTowerSingleCoord] using data
#print axioms chosenTowerSingleData
end Q484.Signed.Direct

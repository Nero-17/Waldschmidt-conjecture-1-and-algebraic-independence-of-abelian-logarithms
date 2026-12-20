import Q484.JointCrystal.PairOrbitCommonN6
import Q484.Upper.GlobalFiber
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General Q484.Upper Q484.Stopping Q484.Crystal
attribute [local instance] primeFact weierstrassAction
set_option maxHeartbeats 1400000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ] [IsGalois K Ω]
    {E : Option ι → WeierstrassCurve.Affine K} (betti : ∀ i, CurveBetti (E i) Ω)
    (N : ℕ) [NeZero N] (M : IntermediateField K Ω) [Normal K M] [DecidableEq M]
    (ρ : (M ≃ₐ[K] M) →* CoordinateAut (Q484.CrystalFull.Letter ι) N)
    (decode : ∀ (g : Ω ≃ₐ[K] Ω) x i t, manyNodeDecode betti N (ρ (g.restrictNormal M) x) i t =
          torsionTranslate N g (manyNodeDecode betti N x i t))

open WeierstrassCurve.Affine

open Q484.Tensor Q484.Compression Q484.Smooth Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
include decode in
theorem pairOrbitUniformN6 :
    ∃ P : (Q484.CrystalFull.Letter ι → ZMod N) → ManyNodePoints E M N,
      (∀ x i j, Point.map (W' := E i) (IsScalarTower.toAlgHom K M Ω) (P x i j).val =
        (manyNodeDecode betti N x i j).val) ∧
      ∀ {d : ℕ} (h : Fin d ≃ Q484.CrystalFull.Letter ι)
    {Ξ X σ D κ W : Type} [Fintype X] [DecidableEq X]
    [Fintype σ] [DecidableEq σ] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W]
    {k k₃ m J d₀ s n₀ : ℕ} {full : Finset σ}
    {q : Fin n₀ → ℕ} [∀ i, NeZero (N * q i)]
    (u : RegisterGrid Ξ X D κ W k₃ m J d₀ N full q)
    (read : ((Fin d → ZMod N) → ManyNodePoints E M N) → Ξ → Matrix X X M)
    (g : M ≃ₐ[K] M) (ψ : M →+* ℂ)
    (natural : ∀ Q j, (read Q j).map g =
      read (fun y i t => torsionTranslate N g (Q y i t)) j)
    (encode : Fin s × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    {U r₁ a r : ℕ} {x bound B₁ b₁ α : ℝ}
    (hr : 0 < r) (hbound : 0 ≤ bound) (hB : 0 ≤ B₁)
    (hb : u.bound ≤ bound) (hM : ∀ j a i l, ‖u.M j a i l‖ ≤ B₁)
    (err fee : ℕ)
    (split : ∀ t l, boundedLetter m l →
      let Q := fun y : Fin d → ZMod N => P (y ∘ h.symm)
      let j := encode t l
      let V := manyNodeBoxMatrix N h (ρ g)
      ∃ L E' : Matrix X X ℂ,
        (read (fun y => Q (curveBoxTransport V.val V.isUnit y)) j).map ψ = u.U₀ j + L + E' ∧
        L.rank ≤ err ∧ (∀ a b, ‖u.U₀ j a b‖ ≤ b₁) ∧ ∀ a b, ‖E' a b‖ ≤ α)
    (hc : ∀ t l, boundedLetter m l → u.cost (encode t l) ≤ fee),
    let A := (↥full → AddChar (faceBox (fun i => N*q i)) ℂ) × (↥full → D)
    let I := ↥full → Fin (tileRows d₀ (∏ i, q i))
    let Y := JetIndex (fullᶜ).card J × (W × (Fin k₃ → Fin N))
    let gap := Fintype.card ((Y × Fin a) × Fin r) - Fintype.card ((Y × A) × I)
    let charge := k * (3 * 2^k) * (err + (fee + gap))
    Fintype.card A * ((Fintype.card I + r - 1) / r) ≤ a →
    charge ≤ 2^(U^2) →
    ((r₁ + (waveIndices x).card * charge : ℕ) : ℝ) ≤
      (Fintype.card (Fin a):ℝ)*Fintype.card (Fin r)*Fintype.card Y*((U:ℝ)^500)⁻¹ →
      OrbitFiber (m₂:=m) (read (fun y => P (y ∘ h.symm))) (ψ.comp g.toAlgHom.toRingHom)
        encode Y (Fin a) (Fin r) U r₁ x bound B₁ b₁ α := by
  obtain ⟨P,hP,act⟩ := pairOrbitCommonN6 betti N M ρ decode
  refine ⟨P,hP,?_⟩
  intro d h Ξ X σ D κ W _ _ _ _ _ _ _ _ _ _ k k₃ m J d₀ s n₀ full q _ u read g ψ
    natural encode U r₁ a r x bound B₁ b₁ α hr hbound hB hb hM err fee split hc
    A I Y gap charge ha hcharge hrank
  let Q := fun y : Fin d → ZMod N => P (y ∘ h.symm)
  refine globalFiber (U:=U) (r₁:=r₁) (x:=x) (a:=a) u (read Q)
    (ψ.comp g.toAlgHom.toRingHom) encode hr hbound hB hb hM err fee ?_ hc ha hcharge hrank
  intro t l hl
  let V := manyNodeBoxMatrix N h (ρ g)
  have eq : (fun y i j => torsionTranslate N g (Q y i j)) =
      (fun y => Q (curveBoxTransport V.val V.isUnit y)) := by
    funext y i j
    exact (act h g y i j).symm
  have he : (read Q (encode t l)).map (ψ.comp g.toAlgHom.toRingHom) =
      (read (fun y => Q (curveBoxTransport V.val V.isUnit y)) (encode t l)).map ψ := by
    rw [← eq, ← natural]
    rfl
  dsimp only
  rw [he]
  exact split t l hl
#print axioms pairOrbitUniformN6
end Q484.JointCrystal


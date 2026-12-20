import Q484.HeightFull.ActionCartierPair
import Q484.HeightFull.ActionUnitEval
import Q484.HeightFull.MarkedUnitKernelRead
import Q484.HeightFull.VectorOpenPoint
namespace Q484.HeightFull
open AlgebraicGeometry.AffineSpace
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Height
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
    {T : Over (Spec (.of K))} [GrpObj T] [IsCommMonObj T]
local notation "E" => C.pointsOver ℂ
local notation "G" => schemePoints T (Over.mk (fieldSpecMap K ℂ))
local notation "D" => Over.mk (fieldSpecMap K ℂ)

theorem actionCartierLine
    (π : T ⟶ C.variety) [IsMonHom π]
    (pC : G →+ E) (hp : ∀ y, (pC y).toMul = y.toMul ≫ π)
    (surj : Function.Surjective pC) (κ : pC.ker ≃+ Additive ℂˣ)
    (q : E) (p : E → ℂ)
    (U V W : C.variety.left.Opens)
    (cover : ∀ a : E, a ≠ 0 → a + q ≠ 0 → a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U)
    (o : Over.mk (𝟙 (Spec (.of K))) ⟶ vectorOpen C V) (ho : o ≫ vectorOpenMap C V = 1)
    {L : Over C.variety.left} {zero : C.variety.left ⟶ L.left}
    (i : Over.mk π.left ⟶ L) [IsOpenImmersion i.left]
    (complement : Set.range i.left = (Set.range zero)ᶜ)
    (charts : ∀ y : C.variety.left, ∃ O : C.variety.left.Opens, y ∈ O ∧ LineChart L zero O)
    (eU : 𝔸(Unit; U.toScheme) ⟶ L.left) [IsOpenImmersion eU]
    (hU : eU ≫ L.hom = (𝔸(Unit; U.toScheme) ↘ U.toScheme) ≫ U.ι)
    (zU : homOfVector (𝟙 U.toScheme) (fun _ : Unit => 0) ≫ eU = U.ι ≫ zero)
    (eV : 𝔸(Unit; V.toScheme) ⟶ L.left) [IsOpenImmersion eV]
    (hV : eV ≫ L.hom = (𝔸(Unit; V.toScheme) ↘ V.toScheme) ≫ V.ι)
    (zV : homOfVector (𝟙 V.toScheme) (fun _ : Unit => 0) ≫ eV = V.ι ≫ zero)
    (eW : 𝔸(Unit; W.toScheme) ⟶ L.left) [IsOpenImmersion eW]
    (hW : eW ≫ L.hom = (𝔸(Unit; W.toScheme) ↘ W.toScheme) ≫ W.ι)
    (zW : homOfVector (𝟙 W.toScheme) (fun _ : Unit => 0) ≫ eW = W.ι ≫ zero)
    (coord : (Spec (.of ℂ) ⟶ L.left) → ℂ)
    (inj : ∀ y z : G, pC y = pC z → coord (y.toMul.left ≫ i.left) = coord (z.toMul.left ≫ i.left) →
      y.toMul.left ≫ i.left = z.toMul.left ≫ i.left)
    (nz : ∀ y : G, coord (y.toMul.left ≫ i.left) ≠ 0)
    (linear : ∀ y : G, ∃ c : ℂ, ∀ z : G, pC z = 0 →
      coord ((y+z).toMul.left ≫ i.left) = c * coord (z.toMul.left ≫ i.left))
    (axis : ∀ l : ℂˣ, coord ((chartInclusion pC κ (Additive.ofMul l)).toMul.left ≫ i.left) = l)
    (pos : ∀ a : E, ∀ h : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U, ∀ k : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V,
      coord (homOfVector (vectorOpenPoint C U a h).left (fun _ : Unit => 1) ≫ eU) =
      coord (homOfVector (vectorOpenPoint C V a k).left (fun _ : Unit => 1) ≫ eV) * p a)
    (neg : ∀ a : E, ∀ h : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U, ∀ k : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ W,
      coord (homOfVector (vectorOpenPoint C U a h).left (fun _ : Unit => 1) ≫ eU) * p (a+q) =
      coord (homOfVector (vectorOpenPoint C W a k).left (fun _ : Unit => 1) ≫ eW)) :
    ∃ (s' : vectorOpen C U ⟶ T) (t' : vectorOpen C V ⟶ T) (w' : vectorOpen C W ⟶ T),
      s' ≫ π = vectorOpenMap C U ∧ t' ≫ π = vectorOpenMap C V ∧ w' ≫ π = vectorOpenMap C W ∧
      ∃ b origin pole : E → G, (∀ a, pC (b a) = a) ∧ (∀ a, pC (origin a) = a) ∧
      (∀ a, pC (pole a) = a) ∧ origin 0 = 0 ∧
      (∀ u : D ⟶ vectorOpen C U, b (Additive.ofMul (u ≫ vectorOpenMap C U)) = Additive.ofMul (u ≫ s')) ∧
      (∀ u : D ⟶ vectorOpen C V, origin (Additive.ofMul (u ≫ vectorOpenMap C V)) = Additive.ofMul (u ≫ t')) ∧
      (∀ u : D ⟶ vectorOpen C W, pole (Additive.ofMul (u ≫ vectorOpenMap C W)) = Additive.ofMul (u ≫ w')) ∧
      (∀ a : E, a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V → a ≠ 0 → a + q ≠ 0 →
        ∃ l : ℂˣ, b a = origin a + chartInclusion pC κ (Additive.ofMul l) ∧ (l : ℂ) = p a) ∧
      (∀ a : E, a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ W → a ≠ 0 → a + q ≠ 0 →
        ∃ l : ℂˣ, b a = pole a + chartInclusion pC κ (Additive.ofMul l) ∧ (l : ℂ) * p (a + q) = 1) := by
  obtain ⟨s,hs,es⟩ := action_unit_eval C π i complement charts eU hU zU
  obtain ⟨t,ht,et⟩ := action_unit_eval C π i complement charts eV hV zV
  obtain ⟨w,hw,ew⟩ := action_unit_eval C π i complement charts eW hW zW
  let val : G → ℂ := fun y => coord (y.toMul.left ≫ i.left)
  refine actionCartierPair π pC hp surj κ q p U V W cover o ho s t w hs ht hw val ?_ ?_ axis ?_ ?_
  · intro y z h e
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    exact (cancel_mono i.left).mp (inj y z h e)
  · intro y z hz
    obtain ⟨c,hc⟩ := linear y
    have h0 : val 0 = 1 := by
      have h := axis 1
      change val (chartInclusion pC κ 0) = 1 at h
      rwa [map_zero] at h
    have he : val (y+0) = c * val 0 := hc 0 (map_zero _)
    rw [add_zero,h0,mul_one] at he
    rw [he]
    exact hc z hz
  · intro a h k
    have eq := pos a h k
    rw [← es,← et] at eq
    refine ⟨?_,eq⟩
    intro e
    rw [e,mul_zero] at eq
    exact nz (Additive.ofMul (vectorOpenPoint C U a h ≫ s)) eq
  · intro a h k
    have eq := neg a h k
    rw [← es,← ew] at eq
    refine ⟨?_,eq⟩
    intro e
    rw [e,mul_zero] at eq
    exact nz (Additive.ofMul (vectorOpenPoint C W a k ≫ w)) eq.symm
#print axioms actionCartierLine
end Q484.HeightFull

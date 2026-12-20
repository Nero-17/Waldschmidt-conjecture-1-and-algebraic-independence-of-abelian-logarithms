import Q484.SignedFull.TransportOrbit
import Q484.CompareFull.Localized

namespace Q484.CompareFull
open Q484.TraceNext
open Q484.TraceComplex
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
open Filter Q484.Scales

open Q484.Perimeter Asymptotics

open Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384


set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

variable {F B₀ Ξ : Type} [Field F] [NumberField F] [Field B₀] [NumberField B₀]
  [Algebra B₀ F] [IsScalarTower ℚ B₀ F]
  (τ : F →ₐ[ℚ] ℂ) (γ : F ≃ₐ[B₀] F) {n₁ r₁ : ℕ}
  (x : ℝ) (digits : Fin (n₁*r₁) × Bool → ℤ → List Ξ)
  (test : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → (Ξ → ℕ) → (Ξ → ℕ) → Prop)

def orbitGoal (I : Type) [Fintype I] [DecidableEq I] (letters : Ξ → Matrix I I F)
    (H b N₀ s₀ : ℕ) : Prop :=
  ∃ w : OrbitLetters τ γ x letters digits, test H b N₀ s₀
    (Fintype.card w.A) (Fintype.card w.I) (Fintype.card w.H) w.U w.V w.digitSize w.digitError
    w.matrixSize w.cost (fun a => (w.error a).rank)

theorem orbitRankBudget {n r R : ℕ} {K y : ℝ} (hy : 0 < y)
    (hb : 2*(R:ℝ)^3*K ≤ y^30) (hr : (r:ℝ) ≤ K*(y^30)⁻¹*n) :
    2*R^3*r ≤ n := by
  have h : 2*(R:ℝ)^3*r ≤ n := calc
    _ ≤ 2*(R:ℝ)^3*(K*(y^30)⁻¹*n) := mul_le_mul_of_nonneg_left hr (by positivity)
    _ = (2*(R:ℝ)^3*K) * (y^30)⁻¹ * n := by ring
    _ ≤ y^30 * (y^30)⁻¹ * n := by gcongr
    _ = n := by rw [mul_inv_cancel₀ (by positivity), one_mul]
  exact_mod_cast h

theorem orbitGoal_pull {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
    {letters : Ξ → Matrix I I F} {letters' : Ξ → Matrix I' I' F} {H b N₀ s₀ : ℕ}
    (back : ∀ u : OrbitLetters τ γ x letters' digits,
        ∃ w : OrbitLetters τ γ x letters digits,
          w.U = u.U ∧ w.V = u.V ∧ w.cost = u.cost ∧
          (∀ a, (w.error a).rank = (u.error a).rank) ∧
          Fintype.card w.A = Fintype.card u.A ∧ Fintype.card w.I = Fintype.card u.I ∧
          Fintype.card w.H = Fintype.card u.H ∧ w.digitSize = u.digitSize ∧
          w.digitError = u.digitError ∧ w.matrixSize = u.matrixSize)
    (got : orbitGoal τ γ x digits test I' letters' H b N₀ s₀) :
    orbitGoal τ γ x digits test I letters H b N₀ s₀ := by
  obtain ⟨u,hu⟩ := got
  obtain ⟨w,a,b',c,d,e',f,i,j,k',l⟩ := back u
  refine ⟨w,?_⟩
  rw [a,b',c,e',f,i,j,k',l,funext d]
  exact hu

theorem orbitSplit {J : Type} [Fintype J] [DecidableEq J] {P Q : Matrix J J ℂ → Prop}
    (map : ∀ Z, P Z → Q Z) {T : Matrix J J ℂ} {K y tol err : ℝ} {R : ℕ}
    (hy : 0 < y) (hb : 2*(R:ℝ)^3*K ≤ y^30) (htol : err ≤ tol)
    (h : ∃ Z L E : Matrix J J ℂ, P Z ∧ Z - T = L + E ∧
       (L.rank:ℝ) ≤ K*(y^30)⁻¹*Fintype.card J ∧ ∀ i j, ‖E i j‖ ≤ err) :
    ∃ Z L E : Matrix J J ℂ, Q Z ∧ Z - T = L + E ∧
       2*R^3*L.rank ≤ Fintype.card J ∧ ∀ i j, ‖E i j‖ ≤ tol := by
  obtain ⟨Z,L,E,hZ,hT,hr,he⟩ := h
  exact ⟨Z,L,E,map Z hZ,hT,orbitRankBudget hy hb hr,fun i j => (he i j).trans htol⟩

def NormalizedOrbitInput (k₁ d m : ℕ) (D E : ℝ)
    (target : Option ℝ) (power : ℕ) (K C : ℝ)
    (S : AddSubgroup ((Fin k₁ → Fin d) → ZMod (m^k₁)))
    (g : (Matrix (Fin d) (Fin d) (ZMod (m^k₁)))ˣ)
    (direction : (Fin k₁ → Fin d) → ℂ)
    (R : ℕ) (tol : ℝ) : Prop :=

    let R₁ := smoothR m
    let α := Fin k₁
    let a₀ := exponent d k₁
    let n := d^k₁
    let J := ⌈(m:ℝ)*R₁^20⌉₊
    let J₀ := jetOrder m
    let N := m^k₁
    let count := ⌈(X m)^3⌉₊
    let β := Fin count
    let k := k₁*(count*d)
    ∀ {G : Type} [Group G] [Fintype G] [DecidableEq G] [NeZero N] [Nonempty β]
    (s : Ξ → ℤ),
    let P := (m:ℝ)*D^(2*a₀)
    let W₀ := (α × β → JetIndex d J₀)
    let P₁ := ↥((fullSelectionIndices α (β × Fin d))ᶜ)
    let F₁ := collapsedFull P₁ (α → β)
    let I₁ := (Fin k → Fin N)
    let Y₁ := Subtype (allowedLabels β (relabelGroup g S : Set ((α → Fin d) → ZMod N)))
    let T₁ := RetainedBox F₁ m J
    let X₀ := Y₁ × ((T₁ × (α × β → G)) × W₀)
    ∀ (letters : Ξ → Matrix X₀ X₀ F),
    let Z := fun l => (letters l).map (orbitEmbedding τ γ)
    ∀ (hindex : (relabelGroup g S).index = m)
    (shift : Ξ → Prop) (reg : Ξ → α × β)
    (M₀ D' : α → Matrix (Fin d) (Fin d) ℂ)
    (hDM : ∀ t, D' t * M₀ t = 1) (h : (α → Fin d) → ℂ)
    (hem : globalFullTransform M₀ h = direction)
    (hdir : ∀ g, ‖h g‖ ≤ (m:ℝ)^power)
    (hM : ∀ t j l, ‖M₀ t j l‖ ≤ (m:ℝ)^power)
    (hD : ∀ t j l, ‖D' t j l‖ ≤ (m:ℝ)^power)
    (e : Fin k ≃ α × β × Fin d) (B : ℕ) (hB : 1 ≤ B)
    (q' : α × β → G → Fin d → ZMod N) (hq' : ∀ r, Function.Bijective (q' r)),
    ∀ (χ : α × β → G → G →* ℂˣ) (hχ : ∀ r, Function.Injective (χ r))
    (enum : Fin n ≃ (α → Fin d))
    (hside : (B:ℝ) ≤ P*R₁^C)
    (l₀ : Ξ) (hsign : ∀ l, (s l).natAbs ≤ 1)
    {Cell : Type} (cell : α × β → JetIndex d J₀ × G → Cell)
    (mat : Ξ → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ)
    (hdiam : ∀ r p q, cell r p = cell r q → ∀ j,
      (singleFreq (q' r) p j - singleFreq (q' r) q j).natAbs ≤ B)
    (hcell : ∀ l i j, mat l i j ≠ 0 → cell (reg l) i = cell (reg l) j)
    (hmat : ∀ l i j, ‖mat l i j‖ ≤ 2^(P*R₁^C))
    (left : ∀ l, shift l →
      let U := simplexSampleU (RingHom.id ℂ) (χ (reg l)) J₀ (M₀ (reg l).1) (q' (reg l))
      let V := simplexSampleD (RingHom.id ℂ) (χ (reg l)) J₀ (D' (reg l).1) (q' (reg l))
      ∃ Z₀ L E₀ : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      Z l = originalShift T₁ Y₁ (reg l) Z₀ ∧ Z₀ - U * mat l * V = L + E₀ ∧
      2*R^3*L.rank ≤ Fintype.card (JetIndex d J₀ × G) ∧
      ∀ p j, ‖E₀ p j‖ ≤ tol)
    (right : ∀ l, ¬ shift l →
      let E := expandMatrix (fullSelectionIndices α (β × Fin d)) (fullDirectionMatrix β h)
      Z l = globalBlocks (fun x : Y₁ => globalJet F₁ m J J₀
        (fun i j => (s l : ℂ) * E i j) χ (ZMod.stdAddChar (1 : ZMod N) ^ s l) q' x.val)),
    let H₀ := Fintype.card (JetIndex (F₁ᶜ).card J × (((P₁ → ZMod N) × W₀) × I₁))
    let total := n*F₁.card
    let steps := gridS k₁ m
    orbitGoal τ γ x digits test X₀ letters H₀ total N steps

theorem LocalizedLetters.orbit {k₁ d m : ℕ} {D E : ℝ}
    {target : Option ℝ} {power : ℕ} {K C : ℝ}
    {S : AddSubgroup ((Fin k₁ → Fin d) → ZMod (m^k₁))}
    {g : (Matrix (Fin d) (Fin d) (ZMod (m^k₁)))ˣ}
    {direction : (Fin k₁ → Fin d) → ℂ}
    {I : Type} [Fintype I] [DecidableEq I] {letters₀ : Ξ → Matrix I I F}
    {H b N₀ s₀ : ℕ}
    (hlocal : LocalizedLetters D E target power K C S g direction (orbitEmbedding τ γ).toRingHom I letters₀ H b N₀ s₀)

    (R : ℕ) (tol : ℝ) (hy : 0 < smoothR m)
    (hb : 2*(R:ℝ)^3*K ≤ (smoothR m)^30)
    (htol : (2:ℝ)^(-((m:ℝ)*D^(2*exponent d k₁)*(smoothR m)^(target.elim 2 (fun t => max (E+3) t + 4)))) ≤ tol)
    (build : NormalizedOrbitInput τ γ x digits test k₁ d m D E target power K C S g direction R tol) :
    orbitGoal τ γ x digits test I letters₀ H b N₀ s₀ := by
  refine hlocal (orbitGoal τ γ x digits test) ?_
  intro R₁ α a₀ n J J₀ N count β k G _ _ _ _ _ s P W₀ P₁ F₁ I₁ Y₁ T₁ X₀
    κ letters Z hindex shift reg M₀ D' hDM h hem hdir hM hD e B hB
    qG hqG q' χ hχ enum hside l₀ hsign Cell cell mat hdiam hcell hmat left right
    H₀ total steps

  have tr :=  transport_orbit_letters (m := m) (L := J) (J := J₀)
    κ g S F₁ hindex (expandMatrix (fullSelectionIndices α (β × Fin d)) (fullDirectionMatrix β h))
    χ qG hqG s shift reg τ γ letters right
  let p := tr.2.2.choose
  have hi := tr.1
  have hq := tr.2.1
  have hl := tr.2.2.choose_spec.2.1
  have hr := tr.2.2.choose_spec.2.2.1
  have back := tr.2.2.choose_spec.2.2.2
  have got := build (G := G) s (fun l => (letters l).submatrix (p.symm.prodCongr (Equiv.refl _)) (p.symm.prodCongr (Equiv.refl _))) hi shift reg M₀ D' hDM h hem hdir hM hD e B hB q' hq
    χ hχ enum hside l₀ hsign cell mat hdiam hcell hmat
    (fun l hsh => orbitSplit (hl l) hy hb htol (left l hsh)) hr
  exact orbitGoal_pull τ γ x digits test (back n₁ r₁ x digits) got

#print axioms LocalizedLetters.orbit
end Q484.CompareFull

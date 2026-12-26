import ZilberPink.TernaryRigidity.Axes
import ZilberPink.TernaryRigidity.Branches
import ZilberPink.TernaryRigidity.Disk
import ZilberPink.TernaryRigidity.Middle

/-!
# Projectivity on a disk of regular periods

The highest rays in a fixed fiber are specified only up to nonzero
scalar. The analytic correspondences respect incidence.
-/

namespace ZilberPink.Fuchsian.SpinSquare
open Matrix Coordinates Filter Set Function PathCover RiemannCover Infinitesimal AffineLine PlaneVariation HalfTurns
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {x y b : punctured P} {A : ℂ → Mat 3}
  {V : Variation (model P) 3} (C : Realization V A) (j : Fin 3)

theorem inside_path {W : Set ℂ} (hw : Convex ℝ W) (hW : W ⊆ punctured P)
    (hx : x.val ∈ W) (hy : y.val ∈ W) :
    ∃ s : Path x y, ∀ t, (s t).val ∈ W := by
  obtain ⟨s, hs⟩ := (hw.isPathConnected ⟨_, hx⟩).joinedIn _ hx _ hy
  let p : Path x y :=
    { toFun := fun t => ⟨s t, hW (hs t)⟩
      continuous_toFun := s.continuous.subtype_mk _
      source' := Subtype.ext s.source
      target' := Subtype.ext s.target }
  exact ⟨p, hs⟩

end
end ZilberPink.Fuchsian.SpinSquare

namespace ZilberPink.Fuchsian.SpinSquare
open Matrix Coordinates Filter Set Function PathCover RiemannCover Infinitesimal AffineLine PlaneVariation HalfTurns
open scoped Topology
noncomputable section

variable {P : Finset ℂ} {x y b : punctured P} {L : ℂ → Mat 3}
  {V : Variation (model P) 3} (C : Realization V L) (j : Fin 3)

abbrev Charts (b : punctured P) := baseAut b → M3 ℚ_[2]

def Congruent {b : punctured P} (A B : Charts b) : Prop :=
  ∀ᶠ σ in fixing b, ∃ t : ℚ_[2], t ≠ 0 ∧ A σ = t • B σ

end
end ZilberPink.Fuchsian.SpinSquare

namespace ZilberPink.Fuchsian.SpinSquare
open Matrix Coordinates Filter Set Function PathCover RiemannCover Infinitesimal AffineLine HalfTurns
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {b : punctured P} {L : ℂ → Mat 3}
  {V : Variation (model P) 3} {C : Realization V L} {j : Fin 3}

abbrev Rturn (Q : M3 ℚ) (a : V3 ℚ) : Mat 3 := castQ ℂ (turn Q a)

theorem Rturn_sq (Q : M3 ℚ) (a : V3 ℚ) (h : polar Q a a ≠ 0) : Rturn Q a * Rturn Q a = 1 :=
  (asChange Q a h).lv

theorem Rturn_rev {Q : M3 ℚ} {a d c : V3 ℚ}
    (hs : Q.transpose = Q) (ha : polar Q a a ≠ 0) (hd : polar Q d d ≠ 0)
    (hc : polar Q c c ≠ 0) (he : Dependent a d c) :
    Rturn Q a * Rturn Q d * Rturn Q c = Rturn Q c * Rturn Q d * Rturn Q a := by
  have hk := (turn_reverse Q a d c).mp (reverse_of_dependent _ _ _ _ ha hd hc (polar_symm Q hs) he)
  simp only [Rturn, castQ,←Matrix.map_mul, hk]

end
end ZilberPink.Fuchsian.SpinSquare

namespace ZilberPink.Fuchsian.SpinSquare
open Matrix Coordinates Filter Set Function PathCover RiemannCover Infinitesimal AffineLine HalfTurns
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

abbrev midTurn (Q : M3 ℚ) (a : V3 ℝ) : Mat 3 := turn (castQ ℂ Q) (Middle.cast a)

theorem midTurn_rat (Q : M3 ℚ) (a : V3 ℚ) : midTurn Q (castV ℝ a) = Rturn Q a := by
  have h : Middle.cast (castV ℝ a) = castV ℂ a := funext fun i => Complex.ofReal_ratCast _
  rw [midTurn, h, Rturn, cast_turn]

theorem continuousAt_midTurn {Q : M3 ℚ} {a : V3 ℝ} (h : polar (castQ ℝ Q) a a ≠ 0) :
    ContinuousAt (midTurn Q) a := by
  have hc : Continuous Middle.cast := continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
  have hn : polar (castQ ℂ Q) (Middle.cast a) (Middle.cast a) ≠ 0 := by
    rw [Middle.polar_cast]
    exact_mod_cast h
  exact (continuous_turn _ _ hn).comp hc.continuousAt

theorem common_region {Q : M3 ℚ} {a : V3 ℝ} (h : polar (castQ ℝ Q) a a ≠ 0)
    {L : Set (Mat 3)} (hL : L ∈ 𝓝 (midTurn Q a)) :
    ∃ O ∈ 𝓝 a, (∀ c d, castV ℝ c ∈ O → castV ℝ d ∈ O → polar Q c d ≠ 0) ∧
      ∀ c, castV ℝ c ∈ O → Rturn Q c ∈ L := by
  have hp : Continuous (fun z : V3 ℝ × V3 ℝ => polar (castQ ℝ Q) z.1 z.2) := by
    simp only [polar, Matrix.toBilin'_apply']
    exact continuous_fst.dotProduct (continuous_const.matrix_mulVec continuous_snd)
  obtain ⟨A, hA, B, hB, he⟩ := mem_nhds_prod_iff.mp (hp.continuousAt.eventually_ne (x := (a, a)) h)
  refine ⟨A ∩ B ∩ (midTurn Q ⁻¹' L), inter_mem (inter_mem hA hB) (continuousAt_midTurn h hL), ?_, ?_⟩
  · intro c d hc hd
    have hk : polar (castQ ℝ Q) (castV ℝ c) (castV ℝ d) ≠ 0 := he (a := (castV ℝ c, castV ℝ d)) ⟨hc.1.1, hd.1.2⟩
    rwa [cast_pair, Rat.cast_ne_zero] at hk
  exact fun c hc => (midTurn_rat Q c) ▸ hc.2

end
end ZilberPink.Fuchsian.SpinSquare

/-!
## Gluing data for a moving ternary ray

The function on completed loops need not be a homomorphism. For
permuted summands it represents a common power of each loop
-/

namespace ZilberPink.Fuchsian.SpinSquare
open Matrix Coordinates Filter Set Function PathCover RiemannCover Infinitesimal AffineLine PlaneVariation HalfTurns
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {P : Finset ℂ} {x y b : punctured P}

structure RayModel (b : punctured P) where
  Q : M3 ℚ
  symm : Q.transpose = Q
  det : Q.det ≠ 0
  sys : Completed b → SO (castQ ℚ_[2] Q)
  cont : Continuous sys
  rigid : LocalAction.RigidCentralizer sys
  compact : LocalAction.CompactTwists sys
  regular : Set (punctured P)
  carried : {y : punctured P} → Path y b → Vec 3
  hom : ∀ {y : punctured P} {p k : Path y b},
    Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk k → carried p = carried k

namespace RayModel
variable (Y : RayModel b)
abbrev q := castQ ℚ_[2] Y.Q
abbrev G := SO Y.q

structure Disk where
  D : Set ℂ
  ho : IsOpen D
  sub : D ⊆ punctured P
  inside : ∀ y : punctured P, y.val ∈ D → y ∈ Y.regular
  p : ∀ y : punctured P, Path y b
  coherent : CoherentOn p D
  label : Fin 3 → ℤ
  H : ℂ → Mat 3
  v : ℂ → Vec 3
  moving : ∀ {t}, t ∈ D → MovingRay label Y.Q (H t) v t
  ray_eq : ∀ {y : punctured P}, y.val ∈ D → ∃ c : ℂ, c ≠ 0 ∧ Y.carried (p y) = c • v y.val
  paired : ∀ {S : RationalChange 3} {T : Set ℂ} {f : ℂ → ℂ},
    Isom Y.Q S → IsOpen T → IsPreconnected T → T.Nonempty →
    T ⊆ D → MapsTo f T D → AnalyticOnNhd ℂ f T → (∀ t ∈ T, rayMatch v S.l t (f t)) →
    ∀ (ι : ℚ_[2] →+* ℂ) (u : Y.G), u.val.val.map ι = S.l →
      LocalAction.IntertwinesOn Y.sys p T f u

def Covered : Prop := ∀ (x : punctured P), x ∈ Y.regular → ∀ p : Path x b,
  ∃ W : Y.Disk, x.val ∈ W.D ∧ Path.Homotopic.Quotient.mk (W.p x) = Path.Homotopic.Quotient.mk p

def asDyadic (a : V3 ℚ) (h : polar Y.Q a a ≠ 0) : Y.G := by
  let Q := Y.q
  let u := castV ℚ_[2] a
  have ha : polar Q u u ≠ 0 := by
    change polar (castQ ℚ_[2] Y.Q) (castV _ a) (castV _ a) ≠ 0
    rw [cast_pair]
    exact_mod_cast h
  let A := turn Q u
  exact ⟨⟨A, A, turn_sq Q u ha, turn_sq Q u ha⟩, turn_preserves Q u ha (congrArg (castQ ℚ_[2]) Y.symm), turn_det Q u ha⟩

theorem cm_turn (a : V3 ℚ) (h : polar Y.Q a a ≠ 0) (ι : ℚ_[2] →+* ℂ) :
    (Y.asDyadic a h).val.val.map ι = (asChange Y.Q a h).l := by
  change (turn (castQ ℚ_[2] Y.Q) (castV _ a)).map ι = castQ ℂ (turn Y.Q a)
  rw [←cast_turn]
  ext i j
  exact map_ratCast ι _

structure Area where
  W : Set ℂ
  ho : IsOpen W
  hc : Convex ℝ W
  sub : W ⊆ punctured P
  inside : ∀ y : punctured P, y.val ∈ W → y ∈ Y.regular
  p : ∀ y : punctured P, Path y b
  coherent : CoherentOn p W
  nz : ∀ y : punctured P, y.val ∈ W → Y.carried (p y) ≠ 0
  inj : ∀ y z : punctured P, y.val ∈ W → z.val ∈ W → ∀ c : ℂ,
    Y.carried (p y) = c • Y.carried (p z) → y=z

variable {Y}

def Area.Reply (U : Area Y) (x : punctured P) (A : Charts b) (N : Set ℂ) (a : V3 ℚ) : Prop :=
  polar Y.Q a a ≠ 0 ∧
  ∃ (D : Set ℂ) (f : ℂ → ℂ), IsOpen D ∧ x.val ∈ D ∧ D ⊆ U.W ∧ MapsTo f D U.W ∧
    ContinuousAt f x.val ∧ f x.val ∈ N ∧
    (∀ y z : punctured P, y.val ∈ D → z.val = f y.val → ∃ t : ℂ,
      (castQ ℂ (turn Y.Q a)).mulVec (Y.carried (U.p y)) = t • Y.carried (U.p z)) ∧
    (∀ᶠ σ in fixing b, ∃ u : Y.G,
      let w := (A σ).mulVec (castV ℚ_[2] a)
      polar Y.q w w ≠ 0 ∧ u.val.val = turn Y.q w ∧
        LocalAction.IntertwinesOn (LocalAction.twist Y.sys σ) U.p D f u)

variable (Y)

def Tracks (p : Path x b) (A : Charts b) : Prop :=
  (∀ᶠ σ in fixing b, (A σ).det ≠ 0) ∧
  ∃ (U : Area Y) (v : V3 ℝ), x.val ∈ U.W ∧
    Path.Homotopic.Quotient.mk (U.p x) = Path.Homotopic.Quotient.mk p ∧
    v ≠ 0 ∧ pairing Y.Q (Middle.cast v) (Y.carried p) = 0 ∧
    ∀ N ∈ 𝓝 x.val, ∃ T ∈ 𝓝 v, ∀ w : V3 ℚ, castV ℝ w ∈ T → U.Reply x A N w

variable {Y}

theorem Tracks.hom {p k : Path x b} {A : Charts b} (hp : Tracks Y p A)
    (h : Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk k) : Tracks Y k A := by
  obtain ⟨hA, U, v, hx, he, hv, hp, hN⟩ := hp
  exact ⟨hA, U, v, hx, he.trans h, hv, by rw [←Y.hom h]; exact hp, hN⟩

end RayModel
end
end ZilberPink.Fuchsian.SpinSquare

namespace ZilberPink.Fuchsian.SpinSquare
open Matrix Coordinates Filter Set Function PathCover RiemannCover Infinitesimal AffineLine PlaneVariation HalfTurns
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {P : Finset ℂ} {x y b : punctured P}
namespace RayModel
variable {Y : RayModel b}

namespace Disk
variable (W : Disk Y) {x : ℂ} {M : Mat 3}
  (T : RayDisk Y.Q W.v x M W.D)
local notation "q₀" => Y.Q
local notation "q₂" => Y.q
local notation "R₀" => Rturn q₀
local notation "ρ" => Y.sys
local notation "l₀" => fixing b

def Deformed (a : V3 ℚ) (B : baseAut b → Y.G) :=
  Perturb q₂ l₀ (castV ℚ_[2] a) (fun σ => (B σ).val.val) ∧
    ∀ᶠ σ in l₀, LocalAction.IntertwinesOn (LocalAction.twist ρ σ) W.p T.D (T.F (R₀ a)) (B σ)

theorem deform {a : V3 ℚ} (ha : polar q₀ a a ≠ 0) (hl : R₀ a ∈ T.L) :
    ∃ B, W.Deformed T a B := by
  have hS := asChange_isom ha (Y.symm)
  have hr : RayDisk.Preserves q₀ (R₀ a) := hS
  have ht := T.inner.trans T.outer
  have hF : MapsTo (T.F (R₀ a)) T.D W.D := fun _ h => T.outer (T.maps hl h)
  obtain ⟨ι⟩ := padic_complex_embedding 2
  have h := W.paired hS T.D_open T.D_convex.isPreconnected ⟨x, T.center⟩ ht hF
    (T.analytic hl) (fun _ h => T.ray hl hr h) ι (Y.asDyadic a ha) (Y.cm_turn a ha ι)
  have hc : Continuous ρ := Y.cont
  have hs : LocalAction.RigidCentralizer ρ := Y.rigid
  obtain ⟨B, hb, he⟩ := h.twist_on hs Y.compact hc T.D_open T.D_convex ⟨x, T.center⟩ ht hF W.coherent
  refine ⟨B,⟨?_, ?_, ?_⟩, he⟩
  · change polar (castQ ℚ_[2] q₀) (castV _ a) (castV _ a) ≠ 0
    rwa [cast_pair, Rat.cast_ne_zero]
  · have hv : Continuous (fun u : Y.G => u.val.val) :=
      Units.continuous_val.comp continuous_subtype_val
    exact (hv.tendsto _).comp hb
  filter_upwards [he] with σ hh
  have hd := Rturn_sq q₀ a ha
  have he := hh.involution (LocalAction.centralizer_twist hs hc σ) (hc.comp (continuous_profiniteAction b σ))
    T.D_open T.center (T.first hl) (T.deriv_ne hl hr hd T.center (T.first hl))
    (T.involution hl hr hd T.center (T.first hl))
  exact ⟨(B σ).property.1, congrArg (fun u : Y.G => u.val.val) he⟩

theorem deform_three {a c d : V3 ℚ} {A B H : baseAut b → Y.G}
    (ha : W.Deformed T a A) (hc : W.Deformed T c B) (hd : W.Deformed T d H)
    (na : polar q₀ a a ≠ 0) (nc : polar q₀ c c ≠ 0) (nd : polar q₀ d d ≠ 0)
    (ja : R₀ a ∈ T.L) (jc : R₀ c ∈ T.L) (jd : R₀ d ∈ T.L) (he : Dependent a c d) :
    ∀ᶠ σ in l₀, A σ * B σ * H σ = H σ * B σ * A σ := by
  have f : RayDisk.Preserves q₀ (R₀ a) := asChange_isom na (Y.symm)
  have g : RayDisk.Preserves q₀ (R₀ c) := asChange_isom nc (Y.symm)
  have h : RayDisk.Preserves q₀ (R₀ d) := asChange_isom nd (Y.symm)
  have hh := T.triple ja jc jd f g h (Rturn_rev (Y.symm) na nc nd he)
  have ca : Continuous ρ := Y.cont
  have hs : LocalAction.RigidCentralizer ρ := Y.rigid
  filter_upwards [ha.2, hc.2, hd.2] with σ h₁ h₂ h₃
  exact h₁.triple h₂ h₃ (LocalAction.centralizer_twist hs ca σ) (ca.comp (continuous_profiniteAction b σ))
    T.D_open T.center (T.first ja) (T.first jd) (T.second jc ja) (T.second jc jd)
    (T.deriv_ne ja f (Rturn_sq _ _ na) T.center (T.first ja))
    (T.deriv_ne jd h (Rturn_sq _ _ nd) T.center (T.first jd))
    (T.deriv_ne jc g (Rturn_sq _ _ nc) (T.first ja) (T.second jc ja))
    (T.deriv_ne jc g (Rturn_sq _ _ nc) (T.first jd) (T.second jc jd)) hh

theorem deform_eq {a c : V3 ℚ} {A B : baseAut b → Y.G}
    (ha : W.Deformed T a A) (hc : W.Deformed T c B) (he : R₀ a = R₀ c) :
    ∀ᶠ σ in l₀, A σ = B σ := by
  have ca : Continuous ρ := Y.cont
  have hs : LocalAction.RigidCentralizer ρ := Y.rigid
  filter_upwards [ha.2, hc.2] with σ h₁ h₂
  rw [he] at h₁
  exact h₁.agree h₂ (LocalAction.centralizer_twist hs ca σ) (ca.comp (continuous_profiniteAction b σ))
    T.D_open T.D_open T.center T.center .rfl (.of_forall fun _ _ _ _ _ => ⟨rfl, rfl⟩)

def Opens (A : Charts b) (a : V3 ℚ) : Prop :=
  polar q₀ a a ≠ 0 ∧ R₀ a ∈ T.L ∧
    ∀ᶠ σ in l₀, ∃ u : Y.G,
      let w := (A σ).mulVec (castV ℚ_[2] a)
      polar q₂ w w ≠ 0 ∧ u.val.val = turn q₂ w ∧ LocalAction.IntertwinesOn (LocalAction.twist ρ σ) W.p T.D (T.F (R₀ a)) u

theorem exists_chart {v : V3 ℝ} (hv : v ≠ 0) {U : Set (V3 ℝ)} (hU : U ∈ 𝓝 v)
    (hpair : ∀ a d, castV ℝ a ∈ U → castV ℝ d ∈ U → polar q₀ a d ≠ 0)
    (hl : ∀ a, castV ℝ a ∈ U → R₀ a ∈ T.L) :
    ∃ A : Charts b, (∀ᶠ σ in l₀, (A σ).det ≠ 0) ∧ ∃ O ∈ 𝓝 v, ∀ a, castV ℝ a ∈ O → W.Opens T A a := by
  classical
  have hn (a) (h : castV ℝ a ∈ U) := hpair a a h h
  have ht (a : V3 ℚ) : ∃ B, castV ℝ a ∈ U → W.Deformed T a B := by
    by_cases h : castV ℝ a ∈ U
    · obtain ⟨B, hB⟩ := W.deform T (hn a h) (hl a h)
      exact ⟨B, fun _ => hB⟩
    exact ⟨fun _ => 1, fun e => (h e).elim⟩
  choose B hB using ht
  let R := fun a σ => (B a σ).val.val
  obtain ⟨A, hA, O, hO, hsub, he⟩ := turn_chart (l := l₀) q₀ R hv hU
    Y.det hpair (fun a h => (hB a h).1)
    (by
      intro a c d ha hc hd he
      filter_upwards [W.deform_three T (hB a ha) (hB c hc) (hB d hd)
        (hn a ha) (hn c hc) (hn d hd) (hl a ha) (hl c hc) (hl d hd) he] with σ h
      exact congrArg (fun u : Y.G => u.val.val) h)
    (by
      rintro a c ha hc _ _ ⟨t, ht, he⟩
      have he' : R₀ a = R₀ c := by rw [he]; exact congrArg (castQ ℂ) (turn_parallel _ _ _ ht.ne')
      filter_upwards [W.deform_eq T (hB a ha) (hB c hc) he'] with σ h
      exact congrArg (fun u : Y.G => u.val.val) h)
  refine ⟨A, hA, O, hO, fun a ha => ⟨hn a (hsub ha), hl a (hsub ha), ?_⟩⟩
  filter_upwards [he a ha,(hB a (hsub ha)).2] with σ h h'
  exact ⟨B a σ, h.1, h.2, h'⟩

end Disk
end RayModel
end
end ZilberPink.Fuchsian.SpinSquare

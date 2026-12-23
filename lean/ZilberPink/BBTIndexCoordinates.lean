import ZilberPink.BBTIndexTrace
import ZilberPink.BBTIndexInterpolant
import ZilberPink.BBTIndexSeparator

/-!
# A finite global coordinate system recovering prescribed germs at every point
-/

/-!
## Localizing a germ at one point of a finite fiber
-/

namespace ZilberPink.RiemannCover.LineProjection

open Set Filter Function
open scoped Topology
noncomputable section

variable {Ω : Type} [TopologicalSpace Ω] {B : LineProjection Ω} {f g : Ω → ℂ} {x : Ω}

def Admissible (B : LineProjection Ω) (f : Ω → ℂ) (x : Ω) : Prop :=
  ContinuousAt f x ∧ ∀ᶠ y in 𝓝 x, y ∈ B.good → B.Germ f y

theorem admissible_const (B : LineProjection Ω) (t : ℂ) (x : Ω) : B.Admissible (fun _ => t) x :=
  ⟨continuousAt_const,.of_forall fun _ _ => ⟨fun _ => t,analyticAt_const,.rfl⟩⟩

theorem Admissible.congr (h : B.Admissible f x) (he : g =ᶠ[𝓝 x] f) : B.Admissible g x := by
  refine ⟨h.1.congr_of_eventuallyEq he,?_⟩
  filter_upwards [h.2,he.eventually_nhds] with y hy hh hu
  obtain ⟨a,ha,he'⟩ := hy hu
  exact ⟨a,ha,(show g =ᶠ[𝓝 y] f from hh).trans he'⟩

theorem Admissible.localize [T2Space Ω] (h : B.Admissible f x) :
    ∃ v : Ω → ℂ, B.NearFiber (B.j x) v ∧ v =ᶠ[𝓝 x] f ∧ ∀ y, B.j y = B.j x → y ≠ x → v y = 0 := by
  classical
  let T := B.j ⁻¹' {B.j x} \ {x}
  letI : Finite T := ((B.finite (B.j x)).subset diff_subset).to_subtype
  choose U V ho hp hu hv hd using fun t : T => t2_separation (show x ≠ t.val from Ne.symm t.property.2)
  let W := {y | ∀ t, y ∈ U t}
  have hw : W ∈ 𝓝 x := eventually_all.mpr fun i => (ho i).mem_nhds (hu i)
  let v := fun y => if y ∈ W then f y else 0
  have hx : v =ᶠ[𝓝 x] f := by filter_upwards [hw] with y hy; exact if_pos hy
  have hn (t : T) : v =ᶠ[𝓝 t.val] fun _ => 0 := by
    filter_upwards [(hp t).mem_nhds (hv t)] with y hy
    exact if_neg (fun he => Set.disjoint_left.mp (hd t) (he t) hy)
  refine ⟨v,fun y hy => ?_,hx,fun y hy he => (hn ⟨y,hy,he⟩).self_of_nhds⟩
  by_cases he : y = x
  · subst y
    exact h.congr hx
  exact (B.admissible_const 0 y).congr (hn ⟨y,hy,he⟩)

end
end ZilberPink.RiemannCover.LineProjection

/-!
## Local analytic recovery from scalar coordinates
-/

namespace ZilberPink.RiemannCover.LineProjection

open Set Filter Function Coordinates PathCover
open scoped Topology
noncomputable section

variable {Ω : Type} [TopologicalSpace Ω] (B : LineProjection Ω) {m : ℕ}

def pos (F : Fin m → Ω → ℂ) (x : Ω) : Vec (m+1) := Fin.cons (B.j x) (fun i => F i x)

theorem continuous_pos {F : Fin m → Ω → ℂ} (h : ∀ i, B.Controlled (F i)) :
    Continuous (B.pos F) := by
  apply continuous_pi
  exact Fin.cases B.proper.continuous (fun i => (h i).continuous)

def Represents (F : Fin m → Ω → ℂ) (v : Ω → ℂ) (x : Ω) : Prop :=
  ∃ g : Vec (m+1) → ℂ, AnalyticAt ℂ g (B.pos F x) ∧ v =ᶠ[𝓝 x] g ∘ B.pos F

variable {B} {x : Ω} {v f : Ω → ℂ}

theorem Germ.represents (h : B.Germ v x) (F : Fin m → Ω → ℂ) : B.Represents F v x := by
  obtain ⟨g,hg,he⟩ := h
  exact ⟨fun u => g (u 0),hg.comp_of_eq (analyticAt_pi_iff.mp analyticAt_id 0) rfl,he⟩

theorem Admissible.exists_lift [T2Space Ω] (h : B.Admissible v x) (hx : B.j x ∈ B.P)
    (hf : B.Controlled f) {s : punctured B.P} (hi : Injective (f ∘ Subtype.val ∘ B.sheets.list s)) :
    ∃ H : Ω → ℂ, B.Controlled H ∧ H x = v x ∧ (∀ y, B.j y = B.j x → y ≠ x → H y = 0) ∧
      ∀ (m : ℕ) (F : Fin m → Ω → ℂ), H ∈ range F → f ∈ range F → B.Represents F v x := by
  obtain ⟨w,hw,hx',hn⟩ := h.localize
  obtain ⟨H,hH,he,g,hg,he'⟩ := hw.interpolant hx hf hi
  refine ⟨H,hH,(he x rfl).trans hx'.self_of_nhds,fun y hy hy' => (he y hy).trans (hn y hy hy'),?_⟩
  rintro n F ⟨j,hj⟩ ⟨k,hk⟩
  let G : Vec (n+1) → ℂ := fun u => u j.succ + ∑ i, (u k.succ)^i.val * g i (u 0)
  have ha (i : Fin (n+1)) : AnalyticAt ℂ (fun u : Vec (n+1) => u i) (B.pos F x) :=
    analyticAt_pi_iff.mp analyticAt_id i
  refine ⟨G,(ha j.succ).add (Finset.analyticAt_fun_sum _ fun i _ =>
    ((ha k.succ).pow _).mul ((hg i).comp_of_eq (ha 0) rfl)),?_⟩
  filter_upwards [hx',(B.proper.continuous.tendsto x).eventually he'] with y hy hh
  change _ = F j y + ∑ i, F k y ^ i.val * g i (B.j y)
  rw [hj,hk,← hy]
  exact hh y rfl

end
end ZilberPink.RiemannCover.LineProjection

/-! ## Choosing finitely many coordinates -/

namespace ZilberPink.RiemannCover.LineProjection

open Set Filter Function Coordinates PathCover
open scoped Topology
noncomputable section

variable {Ω : Type} [TopologicalSpace Ω] (B : LineProjection Ω)

theorem finite_bad : (B.goodᶜ).Finite := by
  refine (B.P.finite_toSet.biUnion fun t _ => B.finite t).subset ?_
  exact fun x hx => mem_iUnion₂.mpr ⟨B.j x,not_not.mp hx,rfl⟩

variable [T2Space Ω]

theorem exists_coordinates (k : Ω → ℕ) (v : ∀ x, Fin (k x) → Ω → ℂ)
    (hv : ∀ x i, B.Admissible (v x i) x) :
    ∃ (m : ℕ) (F : Fin m → Ω → ℂ), (∀ i, B.Controlled (F i)) ∧ Injective (B.pos F) ∧
      ∀ x i, B.Represents F (v x i) x := by
  classical
  obtain ⟨n,f,hf,hi⟩ := B.exists_separators
  obtain ⟨s,hs⟩ := B.P.finite_toSet.exists_notMem
  obtain ⟨j,hj⟩ := hi ⟨s,hs⟩
  let T := (B.goodᶜ : Set Ω)
  letI : Fintype T := B.finite_bad.fintype
  let I := Σ x : T, Option (Fin (k x.val))
  let w : I → Ω → ℂ := fun t => t.2.elim (fun _ => 1) (v t.1.val)
  have hw (t : I) : B.Admissible (w t) t.1.val := by
    rcases t with ⟨x,_ | i⟩
    · exact B.admissible_const 1 _
    exact hv _ i
  choose g hg he hz hr using fun t : I => (hw t).exists_lift (not_not.mp t.1.property) (hf j) hj
  let A := Fin n ⊕ I
  let e := Fintype.equivFin A
  let F := Sum.elim f g ∘ e.symm
  have hf' (i) : f i ∈ range F := ⟨e (.inl i),by simp [F]⟩
  have hg' (i) : g i ∈ range F := ⟨e (.inr i),by simp [F]⟩
  refine ⟨_,F,?_,?_,?_⟩
  · intro i
    change B.Controlled (Sum.elim f g (e.symm i))
    rcases e.symm i with a | b
    · exact hf a
    exact hg b
  · intro x y h
    have hxy : B.j x = B.j y := congrFun h 0
    have hval (u) (hu : u ∈ range F) : u x = u y := by
      obtain ⟨i,rfl⟩ := hu
      exact congrFun h i.succ
    by_cases hx : x ∈ B.good
    · let t : punctured B.P := ⟨B.j x,hx⟩
      obtain ⟨i,hi'⟩ := hi t
      let a : B.good := ⟨x,hx⟩
      let b : B.good := ⟨y,show B.j y ∉ B.P from hxy ▸ hx⟩
      obtain ⟨u,hu⟩ := B.sheets.list_surj (rfl : B.π a = t)
      obtain ⟨w,hw⟩ := B.sheets.list_surj (show B.π b = t from Subtype.ext hxy.symm)
      change B.sheets.list t u = a at hu
      have hh : u = w := hi' (by simpa only [comp_apply,hu,hw] using hval _ (hf' i))
      exact congrArg Subtype.val (hu.symm.trans (hh ▸ hw))
    by_contra hn
    let t : I := ⟨⟨x,hx⟩,none⟩
    exact one_ne_zero ((he t).symm.trans ((hval _ (hg' t)).trans (hz t y hxy.symm (Ne.symm hn))))
  intro x i
  by_cases hx : x ∈ B.good
  · exact ((hv x i).2.self_of_nhds hx).represents F
  let t : I := ⟨⟨x,hx⟩,some i⟩
  exact hr t _ F (hg' t) (hf' j)

end
end ZilberPink.RiemannCover.LineProjection

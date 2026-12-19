import ZilberPink.AABSquare
import ZilberPink.AABLocal
import ZilberPink.AABInterval
import ZilberPink.YPBasis

/-!
# Decomposing loops in a family of punctured lines with a section
-/

namespace ZilberPink.PathCover

open Set Function Path.Homotopic.Quotient unitInterval
noncomputable section

variable {X : Type} [TopologicalSpace X] {x : X}

private theorem diagonal (f : C(I × I,X)) {γ α β : Path x x}
    (hd : ∀ t, f (t,t) = γ t) (hv : ∀ t, f (0,t) = α t) (hh : ∀ t, f (t,1) = β t) :
    mk γ = (mk α).trans (mk β) := by
  let d : Path ((0:I),(0:I)) (1,1) := ⟨⟨fun t => (t,t),continuous_id.prodMk continuous_id⟩,rfl,rfl⟩
  let v : Path ((0:I),(0:I)) (0,1) := ⟨⟨fun t => (0,t),continuous_const.prodMk continuous_id⟩,rfl,rfl⟩
  let h : Path ((0:I),(1:I)) (1,1) := ⟨⟨fun t => (t,1),continuous_id.prodMk continuous_const⟩,rfl,rfl⟩
  have h₀ := ((hd 0).trans γ.source).symm
  have h₁ := ((hv 1).trans α.target).symm
  have h₂ := ((hd 1).trans γ.target).symm
  have ed : (d.map f.continuous).cast h₀ h₂ = γ := by ext t; exact hd t
  have ev : (v.map f.continuous).cast h₀ h₁ = α := by ext t; exact hv t
  have eh : (h.map f.continuous).cast h₁ h₂ = β := by ext t; exact hh t
  have : ContractibleSpace I := (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by simp⟩
  have he := ((SimplyConnectedSpace.paths_homotopic d (v.trans h)).map f).pathCast h₀ h₂
  rw [Path.map_trans,Path.cast_trans _ _ _ h₁ _,ed,ev,eh] at he
  exact Quotient.sound he

structure PlaneFamily (X : Type) [TopologicalSpace X] where
  P : X → Finset ℂ
  w : ℂ
  avoids : ∀ x, w ∉ P x
  motion : ∀ u : C(I,X), ∃ E : PlaneMotion, (∀ z, E.map 0 z = z) ∧
    ∀ t, E.follows (fun s => punctured (P (u s))) (fun _ => w) 0 t

namespace PlaneFamily

variable (D : PlaneFamily X)

abbrev Total := {z : X × ℂ // z.2 ∉ D.P z.1}

def zero (x : X) : punctured (D.P x) := ⟨D.w,D.avoids x⟩
def line (x : X) : C(punctured (D.P x),D.Total) :=
  ⟨fun v => ⟨(x,v.val),v.property⟩,(continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩
def base : C(X,D.Total) :=
  ⟨fun x => ⟨(x,D.w),D.avoids x⟩,(continuous_id.prodMk continuous_const).subtype_mk _⟩

theorem joined_base [PathConnectedSpace X] (x : X) (z : D.Total) : Joined (D.base x) z := by
  let y := z.val.1
  letI := pathConnected_punctured (D.P y)
  let p := PathConnectedSpace.somePath x y
  let q := PathConnectedSpace.somePath (D.zero y) ⟨z.val.2,z.property⟩
  exact ⟨(p.map D.base.continuous).trans (q.map (D.line y).continuous)⟩

theorem split (γ : Path (D.base x) (D.base x)) :
    ∃ (α : Path (D.zero x) (D.zero x)) (β : Path x x),
      Path.Homotopic.Quotient.mk γ = (Path.Homotopic.Quotient.mk (α.map (D.line x).continuous)).trans
        (Path.Homotopic.Quotient.mk (β.map D.base.continuous)) := by
  let u : C(I,X) := ⟨fun t => (γ t).val.1,continuous_fst.comp (continuous_subtype_val.comp γ.continuous)⟩
  let w := fun t => (γ t).val.2
  have hw : Continuous w := continuous_snd.comp (continuous_subtype_val.comp γ.continuous)
  have ha : u 0 = x := congrArg (fun y => y.val.1) γ.source
  have hb : u 1 = x := congrArg (fun y => y.val.1) γ.target
  have hc : w 0 = D.w := congrArg (fun y => y.val.2) γ.source
  have hd : w 1 = D.w := congrArg (fun y => y.val.2) γ.target
  obtain ⟨E,h₀,hE⟩ := D.motion u
  simp only [PlaneMotion.follows,ha] at hE
  let v := fun t => (E.map t).symm (w t)
  have hv : Continuous v := E.joint_inverse.comp (continuous_id.prodMk hw)
  have he (t) : E.map t (v t) = w t := (E.map t).apply_symm_apply _
  have hv' (t) : v t ∈ punctured (D.P x) := ((hE t).1 _).mp (by rw [he]; exact (γ t).property)
  have hv₀ : v 0 = D.w := (h₀ _).symm.trans ((he 0).trans hc)
  have hv₁ : v 1 = D.w := (E.map 1).injective (by rw [he,hd,(hE 1).2])
  let α : Path (D.zero x) (D.zero x) :=
    ⟨⟨fun t => ⟨v t,hv' t⟩,hv.subtype_mk _⟩,Subtype.ext hv₀,Subtype.ext hv₁⟩
  let F : C(I × I,D.Total) :=
    ⟨fun t => ⟨(u t.1,E.map t.1 (v t.2)),((hE t.1).1 _).mpr (hv' t.2)⟩,
      ((u.continuous.comp continuous_fst).prodMk
        (E.joint.comp (continuous_fst.prodMk (hv.comp continuous_snd)))).subtype_mk _⟩
  refine ⟨α,⟨u,ha,hb⟩,diagonal F ?_ ?_ ?_⟩
  · exact fun t => Subtype.ext (Prod.ext rfl (he t))
  · exact fun t => Subtype.ext (Prod.ext ha (h₀ _))
  intro t
  apply Subtype.ext
  change (u t,E.map t (v 1)) = (u t,D.w)
  rw [hv₁,(hE t).2]

end PlaneFamily

end
end ZilberPink.PathCover

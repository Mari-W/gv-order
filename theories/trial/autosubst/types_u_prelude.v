From GV.trial.autosubst Require Import core unscoped.
From Stdlib Require Import Setoid Morphisms Relation_Definitions.
From GV Require types.Points.
Definition fuel : Type := option nat.
Definition tix : Type := (fuel * fuel)%type.
(** The facts of a constraint speak of the points of its environment
    by index and are never substituted (types/Points.v, [bcs]). *)
Definition facts : Type := GV.types.Points.fact -> Prop.


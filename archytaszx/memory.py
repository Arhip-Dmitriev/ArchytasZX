# Copyright 2026 Arkhip A. Dmitriev
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

"""MemoryErrors that the interpreter dropped, raised again as MemoryErrors."""

from __future__ import annotations

import functools
from collections.abc import Callable

_LOST = (
    "error return without exception set",
    "without setting an exception",
)
"""Texts of the SystemError raised when a failed call left no exception."""


def is_memory_error(exc: BaseException) -> bool:
    """Whether ``exc`` is a MemoryError, or a SystemError with a text of :data:`_LOST` or
    caused by a MemoryError."""
    if isinstance(exc, SystemError):
        return isinstance(exc.__cause__, MemoryError) or any(text in str(exc) for text in _LOST)
    return isinstance(exc, MemoryError)


def memory_errors[**P, T](run: Callable[P, T]) -> Callable[P, T]:
    """``run`` with a SystemError of :func:`is_memory_error` raised as a MemoryError."""

    @functools.wraps(run)
    def raising(*args: P.args, **kwargs: P.kwargs) -> T:
        try:
            return run(*args, **kwargs)
        except SystemError as exc:
            if is_memory_error(exc):
                raise MemoryError from exc
            raise

    return raising
